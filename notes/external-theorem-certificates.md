# External theorem certificates in Lean

Design note, 2026-12-14. No certificate extension or compiler modification is implemented here.

A trusted service can check a large Lean proof once, sign a certificate, and let
clients verify the certificate without downloading or replaying the full proof.
The signature authenticates the service's attestation. Accepting the mathematical
statement then relies on that service and its checker being sound.

## Implementation choices

| Mechanism | What the client receives | Lean integration | Trust |
|---|---|---|---|
| Signed proof artifacts | Compiled modules, dependencies, signed manifest | Verify before ordinary imports | Existing proof/import trust plus artifact provenance; full replay remains possible |
| Signed theorem attestation | Statement, environment commitment, signature | Custom command introduces a named external axiom and records provenance | Explicit trust in the signer and its verification policy |
| New certificate declaration | Certificate as a first-class declaration | Modify declaration/kernel/import support and external checkers | A new trusted acceptance rule |

The second option meets the goal of keeping a large proof elsewhere without
forking Lean. Each accepted proposition gets its own named axiom; downstream
`#print axioms` exposes the external dependency. An environment extension can
record the signer, certificate, source revision, and verifier identity. Signature
and trust-policy checks belong in the admission command and build audit.

Stock Lean theorems have a proof expression, checked against their type
([declaration representation](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Declaration.lean),
[kernel declaration checking](https://github.com/leanprover/lean4/blob/v4.34.1/src/kernel/environment.cpp)).
Cryptographic authentication alone does not construct such an expression.
Making certificates a new primitive therefore changes the trusted foundation;
changing only native-code generation would not suffice.

Ordinary imports reuse compiled environments; they do not replay all imported
proofs on every build. Independent replay is a separate operation. Lean's
[validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
describes axiom audits, fresh checking, and Comparator, which checks both proof
validity and agreement with a separately specified statement and its definitions.

## Certificate contents and acceptance

The signed payload should bind:

1. A versioned, canonical encoding of the fully elaborated closed statement,
   including universe parameters. Source text and pretty-printed names are insufficient.
2. The meanings of referenced declarations: a cryptographic commitment to the
   transitive definition environment, plus the exact permitted axiom set.
3. The proof artifact digest and immutable retrieval location, so an auditor can
   replay the external proof even when ordinary clients retain only the certificate.
4. The checker/toolchain identity, including binary or reproducible-build hashes,
   pinned dependencies, and verification policy. The client must approve this
   identity; merely recording a compiler hash does not make that compiler trusted.
5. Certificate format/domain, signer identity, and signature. The private key
   stays with the signer; clients use a configured trusted public key.

The verifier first checks the proof against the intended statement and axiom
policy, then signs the resulting record. The client recomputes its statement and
environment commitments and rejects a mismatch. A compiler upgrade may require
recertification or an explicit compatibility policy. For a first implementation,
hash the full relevant environment rather than optimize dependency tracking.

[leanvfy](https://github.com/theproofnetwork/leanvfy) is related prior art: it
attests executions of a pinned Lean verification workflow using GitHub Actions
and cryptographic provenance. Its workflow has not been installed or audited here;
it is not a built-in Lean theorem-import feature.

## WAP comparison and follow-up findings

The current local implementation at `/Users/me/dev/angles/wap` was inspected
read-only. `wap/extensions/prove/certificates.wap` stores statement and dependency
digests, axiom names, and a hash of the kernel sources. That hash is not a hash of
the entire compiler executable. `wap/extensions/native/driver.wap` verifies
OpenSSH signatures against allowed signers. `wap/kernel/typing.wap` admits
vouched declarations without repeating the proof check.

Two source-based findings need WAP-owner follow-up; neither was reproduced by a test:

- `notes/theory.md:366` describes certificate survival across kernel upgrades,
  while `wap/extensions/prove/certificates.wap:149` requires the current kernel hash.
- `wap/extensions/lasting.wap:22` constructs certificate-backed proofs using an
  internal `·certified : ∀ p : Prop, p` axiom, while recording the original axiom
  list. `wap/extensions/prove/lean.wap:49` exports actual proof dependencies.
  A successful Lean build of such an export is therefore insufficient evidence
  of an independent proof: audit its actual axioms. `--lean` does not itself
  disable certificate loading; `--again` has not been established to bypass all
  kept-declaration paths. Audit that export boundary before using it as a signer.

For Hyper, prefer the existing external Lean proof import when practical (see
[the Schanuel integration note](computable-number-systems.md#external-lean-proof-checked-2026-12-14)).
If the proof must remain external, use a per-statement certified axiom with visible
provenance. Do not copy the universal trust axiom or conceal certificate dependencies.
