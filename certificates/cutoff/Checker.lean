import Mirror
namespace GroupCutoff.Strategy.Profile
inductive Move where
  | c
  | p
  | u : ℕ → Move → Move
  | useAt : ℕ → Move
  | rot : List ℕ → Move → Move
  | t : Move → Move
  | a : Move → Move
  | b : Move → Move
  | s : ℕ → ℕ → Move → Move → Move
open Move

def equal : Profile → Profile → Bool
  | one n,one m => n == m
  | node l r,node x y => equal l x && equal r y
  | _,_ => false

theorem identify {v w : Profile} (a : equal v w = true) : v = w := by
  induction v generalizing w with
  | one j => cases w <;> simp_all [equal]
  | node l r il ir =>
    cases w with
    | one => contradiction
    | node x y =>
      simp only [equal,Bool.and_eq_true] at a
      rw [il a.1,ir a.2]

def inferAt (db : List Claim) (i d h : ℕ) (w : Profile) : Bool :=
  match db[i]? with
  | none => false
  | some (e,k,v) => d == e && h == k && equal w v

theorem lookup {db : List Claim} {i d h : ℕ} {w : Profile} (g : Good db)
    (a : inferAt db i d h w = true) : Bad d h w := by
  unfold inferAt at a
  split at a
  · contradiction
  rename_i e k v eq
  simp only [Bool.and_eq_true,beq_iff_eq] at a
  rw [a.1.1,a.1.2,identify a.2]
  exact g _ (List.mem_of_getElem? eq)

def valid (db : List Claim) : Move → Task → Bool
  | c, .deny d h w => decide (2^h < populations d w.height w)
  | p, .area d h w _ r => decide (2^h < populations d w.height w - populations d w.height (diff w r))
  | useAt i, .deny d h w => inferAt db i d h w
  | rot xs z, .deny d h w => valid db z (.deny d h (shuffle xs w))
  | u i z, .deny d h w => decide (0 < d ∧ 0 < atMask w i) &&
      valid db z (.deny (d-1) (charge h (atMask w i)) (removeFirst (project w i)))
  | t z, .deny d h w => decide (0 < h) && valid db z (.area d (h-1) w w.zeros w.zeros)
  | a z, .area d h _ l _ => valid db z (.deny d h l)
  | b z, .area d h w _ r => valid db z (.deny d h (node (diff w r) r))
  | s i k x y, .area d h w l r =>
      valid db x (.area d h w (put l i (atMask w i + 1 - k)) r) &&
      valid db y (.area d h w l (put r i k))
  | _, _ => false

theorem validate {db : List Claim} (g : Good db) (m : Move) (x : Task)
    (v : valid db m x = true) : conclusion x := by
  induction m generalizing x with
  | c =>
    cases x with
    | deny => exact cap v
    | area => contradiction
  | p =>
    cases x with
    | deny => contradiction
    | area => exact finalPos v
  | useAt i =>
    cases x with
    | area => contradiction
    | deny => exact lookup (i := i) g v
  | rot xs z ih =>
    cases x with
    | area => contradiction
    | deny => exact reordered xs (ih _ v)
  | u i z ih =>
    cases x with
    | area => contradiction
    | deny =>
      simp only [valid,Bool.and_eq_true] at v
      exact disclose i v.1 (ih _ v.2)
  | t z ih =>
    cases x with
    | area => contradiction
    | deny d h w =>
      cases h with
      | zero => simp [valid] at v
      | succ h =>
        rw [valid,Bool.and_eq_true] at v
        exact ruledOut (ih _ v.2)
  | a z ih =>
    cases x with
    | deny => contradiction
    | area d h w l r => exact neg (ih (.deny d h l) v)
  | b z ih =>
    cases x with
    | deny => contradiction
    | area d h w l r => exact pos (ih (.deny d h (node (diff w r) r)) v)
  | s i k x y ih jh =>
    cases x with
    | deny => contradiction
    | area d h w l r =>
      rw [valid,Bool.and_eq_true] at v
      exact cut i k (ih _ v.1) (jh _ v.2)

theorem checked {d h : ℕ} {w : Profile} {db : List Claim} (g : Good db) (m : Move)
    (v : valid db m (.deny d h w) = true) : Bad d h w := validate g m _ v
end GroupCutoff.Strategy.Profile
