import Std
theorem t (x y : Int) (h : x >= 0 ∧ y > 0 ∧ y <= x) : x - y >= 0 := by omega
