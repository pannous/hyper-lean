import Hyper.HyperListSemantics
import Hyper.HyperAlgebraic

/-! Lists with rational exponents form a computable subring of `HyperAlgebraic.Number`.

A term `(c, q)` means `c·ω^q`; read at a large real `s` it is `s ↦ κ(c)·s^κ(q)`.
Exponents live in `𝔽 = ℚ(π,e)`, so the germ reading is defined for every list.
It lands in the *algebraic* hyperreals `Number` only for rational exponents
(`IsRational`): `ω^(p/d)` is a root of `Y^d - ω^p`, but `ω^π` is transcendental.
On rational lists `toNumber` respects `+ - ·`, identifies exactly the lists with
equal coefficients (`coeffAt`), and turns the list order (`leadSign`, the sign
of the highest-order term) into the order of `Number`. So every `native_decide`
fact about rational lists is a theorem about the root-closed hyperreals.
(The order of all lists, any exponents, is certified in `Hyper/HyperFraction.lean`.) -/

noncomputable section
namespace HyperListBridge
open Filter HyperAlgebraic HyperListSemantics Hypers

/-- Real reading of a coefficient (an order-embedding ring hom). -/
local notation "κ" => CoefficientBackend.toReal

/-! ### Laurent expressions as germs -/

/-- `c·ω^q` read at `s`. -/
def termValue (c q : 𝔽) (s : ℝ) : ℝ := κ c * s ^ κ q

/-- A list read at `s`: the sum of its terms. -/
def listValue (xs : HyperList) (s : ℝ) : ℝ := (xs.map fun p => termValue p.1 p.2 s).sum

/-- `ω^q` read at `s`. -/
def powerGerm : Multiplicative ℰ →* Germs where
  toFun q := ↑(fun s : ℝ => s ^ κ q.toAdd)
  map_one' := congrArg _ (funext fun s => by simp)
  map_mul' a b := by
    rw [← Germ.coe_mul]
    exact Germ.coe_eq.mpr ((eventually_gt_atTop 0).mono fun s hs => by
      simp [map_add, Real.rpow_add hs])

def coefficientGerm : 𝔽 →+* Germs :=
  (Germ.coeRingHom atTop).comp ((Pi.constRingHom ℝ ℝ).comp κ)

def laurentGerm : Laurent →+* Germs :=
  AddMonoidAlgebra.liftNCRingHom coefficientGerm powerGerm fun _ _ => Commute.all _ _

theorem laurentGerm_single (q : ℰ) (c : 𝔽) :
    laurentGerm (AddMonoidAlgebra.single q c) = ↑(termValue c q) := by
  change AddMonoidAlgebra.liftNC _ _ _ = _
  rw [AddMonoidAlgebra.liftNC_single]
  rfl

theorem laurentGerm_interpret (xs : HyperList) : laurentGerm (interpret xs) = ↑(listValue xs) := by
  induction xs with
  | nil => simp [interpret]; rfl
  | cons p xs ih =>
    rcases p with ⟨c, q⟩
    rw [interpret, map_add, laurentGerm_single, ih, ← Germ.coe_add]
    congr 1

/-! ### Every term is an algebraic root -/

theorem coe_omega : ((HyperAlgebraic.omega : Number) : Germs) = ↑(fun s : ℝ => s) := by
  rw [HyperAlgebraic.omega, coe_ofBase]
  congr 1
  funext s
  simp [EventualValue.valueAt, AlgebraicHyperreal.omega]

theorem coe_omega_zpow (p : ℤ) :
    ((HyperAlgebraic.omega ^ p : Number) : Germs) = ↑(fun s : ℝ => s ^ p) := by
  cases p with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, SubmonoidClass.coe_pow, coe_omega, ← Germ.coe_pow]
    congr 1
  | negSucc n =>
    rw [zpow_negSucc, coe_inv, SubmonoidClass.coe_pow, coe_omega, ← Germ.coe_pow, ← Germ.coe_inv]
    congr 1

/-- A rational-exponent term is an algebraic root. -/
theorem termValue_mem (c : 𝔽) (q : ℚ) : (↑(termValue c q) : Germs) ∈ subring := by
  have hκ : κ (q : 𝔽) = (q : ℝ) := map_ratCast κ q
  refine ⟨⟨termValue c q, rfl, (eventually_gt_atTop 0).mono fun s hs =>
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hs.ne'))⟩, ?_⟩
  have hpow : (↑(termValue c q) : Germs) ^ q.den =
      ((ofReal ((κ c) ^ q.den) * HyperAlgebraic.omega ^ q.num : Number) : Germs) := by
    rw [← Germ.coe_pow, Subring.coe_mul, coe_omega_zpow]
    change _ = ((ofBase (RatFunc.C _) : Number) : Germs) * _
    rw [coe_const, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr ((eventually_gt_atTop 0).mono fun s hs => by
      simp only [termValue, hκ, Pi.pow_apply, Pi.mul_apply, mul_pow]
      rw [← Real.rpow_natCast (s ^ (q : ℝ)), ← Real.rpow_mul hs.le, ← Real.rpow_intCast]
      congr 2
      exact_mod_cast Rat.mul_den_eq_num q)
  exact IsAlgebraic.of_pow q.den_pos (hpow ▸ (mem _).2)

/-- All exponents with a nonzero coefficient are rational. -/
def IsRational (x : HyperList) : Prop := ∀ q ∈ (interpret x).coeff.support, ∃ r : ℚ, q = r

theorem laurentGerm_mem {z : Laurent} (h : ∀ q ∈ z.coeff.support, ∃ r : ℚ, q = r) :
    laurentGerm z ∈ subring := by
  rw [← AddMonoidAlgebra.sum_coeff_single z, map_finsuppSum]
  refine subring.sum_mem fun q hq => ?_
  obtain ⟨r, rfl⟩ := h q hq
  beta_reduce
  rw [laurentGerm_single]
  exact termValue_mem _ r

theorem isRational_of_terms {x : HyperList} (h : ∀ p, List.Mem p x → ∃ r : ℚ, p.2 = r) :
    IsRational x := by
  induction x with
  | nil => simp [IsRational, interpret]
  | cons p x ih =>
    rcases p with ⟨c, e⟩
    intro q hq
    simp only [interpret, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single] at hq
    rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq | hq
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]
      exact h (c, e) (List.Mem.head _)
    · exact ih (fun p hp => h p (List.Mem.tail _ hp)) q hq

/-- A list whose exponents are given in ℚ. -/
def ofRationalTerms (l : List (𝔽 × ℚ)) : HyperList := l.map fun p => (p.1, (p.2 : ℰ))

theorem isRational_ofRationalTerms (l : List (𝔽 × ℚ)) : IsRational (ofRationalTerms l) :=
  isRational_of_terms fun p hp => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp (show p ∈ List.map _ l from hp)
    exact ⟨q.2, rfl⟩

theorem interpret_merge (x y : HyperList) : interpret (x + y) = interpret x + interpret y := by
  have h (e : ℰ) : coeffAt (x + y) e = coeffAt x e + coeffAt y e := coeffAt_merge x y e
  ext e
  simpa using h e

theorem interpret_negate (x : HyperList) : interpret (-x) = -interpret x := by
  have h (e : ℰ) : coeffAt (-x) e = -coeffAt x e := coeffAt_neg_map x e
  ext e
  simpa using h e

theorem interpret_times (x y : HyperList) : interpret (x * y) = interpret x * interpret y :=
  interpret_mul x y

theorem IsRational.add {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    IsRational (x + y) := by
  intro q hq
  rw [interpret_merge, AddMonoidAlgebra.coeff_add] at hq
  rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
  exacts [hx q h, hy q h]

theorem IsRational.neg {x : HyperList} (hx : IsRational x) : IsRational (-x) := by
  intro q hq
  rw [interpret_negate, AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hq; exact hx q hq

theorem IsRational.sub {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    IsRational (x - y) := hx.add hy.neg

theorem IsRational.mul {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    IsRational (x * y) := by
  intro q hq
  rw [interpret_times] at hq
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hq)
  obtain ⟨r, rfl⟩ := hx a ha
  obtain ⟨t, rfl⟩ := hy b hb
  exact ⟨r + t, by push_cast; rfl⟩

theorem IsRational.simplify {x : HyperList} (hx : IsRational x) : IsRational (simplify x) := by
  intro q hq; rw [interpret_simplify] at hq; exact hx q hq

/-! ### The bridge -/

/-- A rational-exponent list as an algebraic hyperreal. -/
def toNumber (xs : HyperList) (h : IsRational xs) : Number :=
  ⟨laurentGerm (interpret xs), laurentGerm_mem h⟩

theorem coe_toNumber (xs : HyperList) (h : IsRational xs) :
    ((toNumber xs h : Number) : Germs) = ↑(listValue xs) :=
  laurentGerm_interpret xs

theorem toNumber_nil (h : IsRational []) : toNumber [] h = 0 :=
  Subtype.ext (by simp [toNumber, interpret])

theorem toNumber_congr {x y : HyperList} (hx : IsRational x) (hy : IsRational y)
    (h : ∀ e, coeffAt x e = coeffAt y e) : toNumber x hx = toNumber y hy :=
  Subtype.ext (congrArg laurentGerm ((interpret_eq_iff x y).mpr h))

theorem toNumber_add {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    toNumber (x + y) (hx.add hy) = toNumber x hx + toNumber y hy :=
  Subtype.ext (by simp only [toNumber, interpret_merge, map_add]; rfl)

theorem toNumber_neg {x : HyperList} (hx : IsRational x) :
    toNumber (-x) hx.neg = -toNumber x hx :=
  Subtype.ext (by simp only [toNumber, interpret_negate, map_neg]; rfl)

theorem toNumber_sub {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    toNumber (x - y) (hx.sub hy) = toNumber x hx - toNumber y hy := by
  change toNumber (x + -y) (hx.add hy.neg) = _
  rw [toNumber_add hx hy.neg, toNumber_neg hy, sub_eq_add_neg]

theorem toNumber_mul {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    toNumber (x * y) (hx.mul hy) = toNumber x hx * toNumber y hy :=
  Subtype.ext (by simp only [toNumber, interpret_times, map_mul]; rfl)

theorem toNumber_simplify {x : HyperList} (hx : IsRational x) :
    toNumber (simplify x) hx.simplify = toNumber x hx :=
  toNumber_congr _ _ (coeffAt_simplify x)

/-! ### The leading term decides the sign (any exponents, at germ level) -/

theorem listValue_cons_factor (r e : 𝔽) (rest : HyperList) {s : ℝ} (hs : 0 < s) :
    listValue ((r, e) :: rest) s =
      s ^ κ e * (κ r + (rest.map fun p => κ p.1 * s ^ (κ p.2 - κ e)).sum) := by
  simp only [listValue, termValue, List.map_cons, List.sum_cons, mul_add, ← List.sum_map_mul_left]
  congr 1
  · ring
  · congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [mul_left_comm, ← Real.rpow_add hs, add_sub_cancel]

theorem sign_coefficient (r : 𝔽) : SignType.sign (κ r) = SignType.sign r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [sign_neg h, sign_neg (by simpa using CoefficientBackend.toReal_lt_toReal.mpr h)]
  · simp [h]
  · rw [sign_pos h, sign_pos (by simpa using CoefficientBackend.toReal_lt_toReal.mpr h)]

theorem eventually_sign_listValue {r e : 𝔽} {rest : HyperList} (hr : r ≠ 0)
    (hlower : ∀ p, List.Mem p rest → p.2 < e) :
    ∀ᶠ s in atTop, SignType.sign (listValue ((r, e) :: rest) s) = SignType.sign r := by
  have hlimit : Tendsto (fun s : ℝ => κ r + (rest.map fun p => κ p.1 *
      s ^ (κ p.2 - κ e)).sum) atTop (nhds (κ r)) := by
    have hterms := tendsto_list_sum (l := rest) (x := atTop)
      (f := fun p (s : ℝ) => κ p.1 * s ^ (κ p.2 - κ e)) (a := fun _ => 0) fun p hp => by
        have hneg : 0 < κ e - κ p.2 :=
          sub_pos.mpr (CoefficientBackend.toReal_lt_toReal.mpr (hlower p hp))
        simpa [neg_sub] using (tendsto_rpow_neg_atTop hneg).const_mul (κ p.1)
    simpa using tendsto_const_nhds.add hterms
  have hr' : κ r ≠ 0 := (map_ne_zero κ).mpr hr
  have hinner : ∀ᶠ s in atTop, SignType.sign (κ r + (rest.map fun p => κ p.1 *
      s ^ (κ p.2 - κ e)).sum) = SignType.sign (κ r) := by
    rcases lt_or_gt_of_ne hr' with hneg | hpos
    · filter_upwards [hlimit.eventually (eventually_lt_nhds hneg)] with s hs
      rw [sign_neg hs, sign_neg hneg]
    · filter_upwards [hlimit.eventually (eventually_gt_nhds hpos)] with s hs
      rw [sign_pos hs, sign_pos hpos]
  filter_upwards [hinner, eventually_gt_atTop 0] with s hs hpos
  rw [listValue_cons_factor r e rest hpos, sign_mul, hs, sign_pos (Real.rpow_pos_of_pos hpos _),
    one_mul, sign_coefficient]

/-! ### On rational lists: the list order and equality are those of `Number` -/

/-- `leadSign` (sign of the highest-order term of the canonical form) is the sign in `Number`. -/
theorem leadSign_cases {x : HyperList} (hx : IsRational x) :
    (leadSign x = .eq ∧ toNumber x hx = 0) ∨ (leadSign x = .lt ∧ toNumber x hx < 0) ∨
      (leadSign x = .gt ∧ 0 < toNumber x hx) := by
  rw [← toNumber_simplify hx]
  unfold leadSign
  have hsorted := simplify_pairwise_lt x
  have hnonzero := simplify_nonzero x
  generalize hx.simplify = hl
  generalize simplify x = l at hsorted hnonzero hl ⊢
  cases l with
  | nil => exact Or.inl ⟨rfl, toNumber_nil _⟩
  | cons p rest =>
    rcases p with ⟨r, e⟩
    have hr : r ≠ 0 := hnonzero (r, e) (List.Mem.head _)
    have hsign := eventually_sign_listValue hr fun q hq => (List.pairwise_cons.mp hsorted).1 q hq
    have hcompare :=
      lt_iff_eventually (coe_toNumber ((r, e) :: rest) hl).symm (g := 0) (y := 0) rfl
    have hcompare' :=
      lt_iff_eventually (f := 0) (x := 0) rfl (coe_toNumber ((r, e) :: rest) hl).symm
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · refine Or.inr (Or.inl ⟨by simp [not_lt.mpr hneg.le], hcompare.mpr ?_⟩)
      exact hsign.mono fun s hs => sign_eq_neg_one_iff.mp (by rw [hs, sign_neg hneg])
    · refine Or.inr (Or.inr ⟨by simp [hpos], hcompare'.mpr ?_⟩)
      exact hsign.mono fun s hs => sign_eq_one_iff.mp (by rw [hs, sign_pos hpos])

theorem toNumber_lt_zero_iff {x : HyperList} (hx : IsRational x) :
    toNumber x hx < 0 ↔ leadSign x = .lt := by
  rcases leadSign_cases hx with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h, h']
  · simp [h, h']
  · simp [h, h'.le.not_gt]

theorem toNumber_pos_iff {x : HyperList} (hx : IsRational x) :
    0 < toNumber x hx ↔ leadSign x = .gt := by
  rcases leadSign_cases hx with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h, h']
  · simp [h, h'.le.not_gt]
  · simp [h, h']

theorem toNumber_nonneg_iff {x : HyperList} (hx : IsRational x) :
    0 ≤ toNumber x hx ↔ leadSign x ≠ .lt := by
  rw [← not_lt, toNumber_lt_zero_iff]

theorem toNumber_eq_zero_iff {x : HyperList} (hx : IsRational x) :
    toNumber x hx = 0 ↔ leadSign x = .eq := by
  rcases leadSign_cases hx with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h, h']
  · simp [h, h'.ne]
  · simp [h, h'.ne']

theorem lt_iff_toNumber_lt {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    x < y ↔ toNumber x hx < toNumber y hy := by
  change leadSign (x - y) = Ordering.lt ↔ _
  rw [← toNumber_lt_zero_iff (hx.sub hy), toNumber_sub hx hy, sub_neg]

theorem le_iff_toNumber_le {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    x ≤ y ↔ toNumber x hx ≤ toNumber y hy := by
  change leadSign (x - y) ≠ Ordering.gt ↔ _
  rw [Ne, ← toNumber_pos_iff (hx.sub hy), toNumber_sub hx hy, sub_pos, not_lt]

theorem toNumber_eq_iff {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    toNumber x hx = toNumber y hy ↔ ∀ e, coeffAt x e = coeffAt y e := by
  refine ⟨fun h e => ?_, toNumber_congr hx hy⟩
  have hsign : leadSign (x - y) = .eq := by
    rw [← toNumber_eq_zero_iff (hx.sub hy), toNumber_sub hx hy, h, sub_self]
  have hnil : simplify (x - y) = [] := by
    unfold leadSign at hsign
    split at hsign
    · assumption
    · split_ifs at hsign
  have hdiff : coeffAt (x - y) e = coeffAt x e - coeffAt y e := by
    have hmerge : coeffAt (x - y) e = coeffAt x e + coeffAt (-y) e := coeffAt_merge x (-y) e
    have hneg : coeffAt (-y) e = -coeffAt y e := coeffAt_neg_map y e
    rw [hmerge, hneg, ← sub_eq_add_neg]
  have hzero := coeffAt_simplify (x - y) e
  rw [hnil, coeffAt_nil, hdiff] at hzero
  exact sub_eq_zero.mp hzero.symm

/-- Two rational lists denote the same hyperreal iff their canonical forms agree: decidable. -/
theorem toNumber_eq_iff_simplify_eq {x y : HyperList} (hx : IsRational x) (hy : IsRational y) :
    toNumber x hx = toNumber y hy ↔ simplify x = simplify y := by
  rw [toNumber_eq_iff]
  refine ⟨simplify_eq_of_coeffAt_eq, fun h e => ?_⟩
  rw [← coeffAt_simplify x, h, coeffAt_simplify]

/-- Decide semantic equality by comparing canonical forms with `List`'s own `DecidableEq`.
Use as `toNumber_eq_of_decide _ _ (by native_decide)`. -/
theorem toNumber_eq_of_decide {x y : HyperList} (hx : IsRational x) (hy : IsRational y)
    (h : @decide (simplify x = simplify y) (instDecidableEqList (simplify x) (simplify y)) = true) :
    toNumber x hx = toNumber y hy :=
  (toNumber_eq_iff_simplify_eq hx hy).mpr (@of_decide_eq_true _ (instDecidableEqList _ _) h)

end HyperListBridge
