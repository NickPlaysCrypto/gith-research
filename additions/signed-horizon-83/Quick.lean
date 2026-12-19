import Window

namespace Window

def quick (lo len : ℕ) (odds : List ℕ) (rs : Rows) (t : ModCut.Tree) :=
  ModCut.run (base^(lo+len) : ℤ).natAbs (2*base^(lo-1) : ℤ).natAbs t (product rs)
    (inputs lo len 1 rs ++ outputs odds)

theorem quick_eq (lo len : ℕ) (odds : List ℕ) (rs : Rows) (t : ModCut.Tree) :
    quick lo len odds rs t = valid lo len odds rs t :=
  ModCut.run_eq (pow_pos (show 0 < base by decide) _)
    (mul_nonneg (by decide) (pow_pos (show 0 < base by decide) _).le) _ _ _

end Window
