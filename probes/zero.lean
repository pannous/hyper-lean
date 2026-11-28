import Hyper.PiEField
example : (0 : PiEField) = [] := rfl
example : PiEField.piGen - PiEField.piGen = 0 := by native_decide
example : (2 : PiEField) = [(2,0,0)] := by native_decide
