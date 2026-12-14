import Height

namespace FactorialCircuit
inductive E
  | one
  | two
  | add (x y : E)
  | sub (x y : E)
  | mul (x y : E)

namespace E
noncomputable def value : E → ℤ :=
  E.rec 1 2 (fun _ _ x y => x+y) (fun _ _ x y => x-y) (fun _ _ x y => x*y)

noncomputable def run (m : ℕ) : E → ℕ :=
  E.rec 1 2 (fun _ _ x y => (x+y)%m) (fun _ _ x y => (x+m-y)%m)
    (fun _ _ x y => (x*y)%m)

noncomputable def depth : E → ℕ :=
  E.rec 0 0 (fun _ _ x y => max x y+1) (fun _ _ x y => max x y+1)
    (fun _ _ x y => max x y+1)
end E
end FactorialCircuit
