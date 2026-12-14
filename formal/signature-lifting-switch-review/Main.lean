import DiskLip
import Routing
import SeedTransfer

/-!
Two guarantees for one explicit decoder on all edges. The first controls
distance to the output by the largest triangle error. The second controls
sensitivity to the input without a seed, degree or word-length factor.
-/
namespace Switch.Quantitative
open Equiv Switch.Incidence Switch.Assembly Switch.Gluing Switch.DiskLip
open Switch.DiskGeometry Switch.Amplify Switch.Repair Switch.Routing
open Switch.Compiler
noncomputable section

variable {R α ι κ J : Type} {j : Bool} {L n : ℕ} {σ : Perm (Slot R)}
    {K : Set (FreeGroup κ)} {η e δ : ℝ}

structure Data (H : Schedule σ K j ι J L n) (α : Type) where
  old : Field (Vertex R) α
  disk : Test (anchors H) → ℕ → ℕ → Perm α

variable {H : Schedule σ K j ι J L n}
def decode (x : Data H α) : Data H α where
  old := corrected (plan H) x.old
  disk t := panel (anchors H) x.old t (x.disk t)

structure Solution (x : Data H α) : Prop where
  old : Flat (shape σ) x.old
  reverse : ∀ t u v, x.disk t u v = (x.disk t v u)⁻¹
  product : ∀ t u v w, x.disk t u v * x.disk t v w = x.disk t u w
  attach : ∀ t i, i < size t → boundary (x.disk t) (size t) i = border x.old t i

theorem exactOutput (x : Data H α) : Solution (decode x) := by
  refine ⟨decoderFlat H _,fun _ => (flatRules _).1,fun _ => (flatRules _).2,?_⟩
  exact fun t _ hi => integrateClose (x.disk t) (closes x.old t) hi

variable [Fintype α] [Nonempty α] [DecidableEq α] {x z : Data H α}

structure DistLE (x z : Data H α) (e : ℝ) : Prop where
  old : Close (shape σ) x.old z.old e
  disk : ∀ t u v, DiskEdge (size t) u v → hamming (x.disk t u v) (z.disk t u v) ≤ e

def Tests (x : Data H α) (η : ℝ) := Triangles x.old x.disk η

theorem sensitivity (he : 0 ≤ e) (near : DistLE x z e) : DistLE (decode x) (decode z) (13*e) := by
  refine ⟨decoderClose H he near.old,?_⟩
  intro t u v h
  exact (panelClose he (P:=layout σ) near.old t (near.disk t) u v h).trans (by linarith)

theorem localCost (hη : 0 ≤ η) (he : 0 ≤ e) (tri : Tests x η)
    (cl : Close (shape σ) x.old (decode x).old e) (t : Test (anchors H)) :
    ∀ u v, DiskEdge (size t) u v →
      hamming (x.disk t u v) ((decode x).disk t u v) ≤ 11*e+58*η := by
  let f := x.disk t
  let q := path (anchors H) x.old t
  let W := potential f q (size t)
  have tree : ∀ a, a+1 < size t → move (gauge f W a (a+1)) ≤ e := by
    intro a ha
    rw [gaugeCost,integrateStep f q ha]
    have z : hamming (boundary f (size t) a) (q a) ≤ e := by
      rw [show boundary f (size t) a = border x.old t a from tri.attach _ _ (by omega)]
      exact borderNear (P:=layout σ) cl t a
    rwa [boundary,Nat.mod_eq_of_lt ha] at z
  have h := everyEdge (lengths t).1 (lengths t).2 he hη
    (gaugeReverse W (tri.reverse t)) (fun _ h => radialGauge _ _ h)
    tree (fun a b ha hb => gaugeSector W (tri.ring t a b ha hb))
    (fun a b c ha hb hc hd => gaugeFace W (tri.core t a b c ha hb hc hd))
  intro a b haf
  change hamming (f a b) (flat W a b) ≤ _
  rw [← gaugeCost]; exact h a b haf

def A (L : ℕ) (δ : ℝ) := 58*(1+11*guarantee L δ)

theorem repair (obs : Obstruction K δ) (hd : 0 < δ) (hd' : δ < 1)
    (hl : 19 ≤ L) (he : 0 ≤ η) (tri : Tests x η) :
    Solution (decode x) ∧ DistLE x (decode x) (A L δ * η) := by
  have t := uniformRepair (plan H) obs hd hd' hl (by positivity) (diskChecks he tri)
  have pos : 0 ≤ guarantee L δ := by
    have q := ratePositive hd hd'
    unfold guarantee factorCost
    positivity
  have cmp : guarantee L δ * (58*η) ≤ A L δ * η := by
    unfold A; nlinarith [mul_nonneg pos he]
  refine ⟨exactOutput x,⟨⟨fun col v h => (t.2.1 col v h).trans cmp,
    fun v w h => (t.2.2 v w h).trans cmp⟩,?_⟩⟩
  rw [show A L δ * η = 11*(guarantee L δ * (58*η))+58*η by unfold A; ring]
  exact localCost he (by positivity) tri t.2

theorem fixes (obs : Obstruction K δ) (hd : 0 < δ) (hd' : δ < 1)
    (hl : 19 ≤ L) (tri : Tests x 0) : DistLE x (decode x) 0 := by
  simpa using (repair obs hd hd' hl le_rfl tri).2

theorem benchmark (obs : Obstruction K δ) (hd : 0 < δ) (hd' : δ < 1)
    (hl : 19 ≤ L) (he : 0 ≤ e) (near : DistLE x z e) (flatZ : Tests z 0) :
    DistLE x (decode x) (14*e) := by
  have a := fixes obs hd hd' hl flatZ
  have b := sensitivity he near
  have tri {p q u v : Perm α} (s : hamming p q ≤ e)
      (t : hamming q u ≤ 0) (r : hamming v u ≤ 13*e) :
      hamming p v ≤ 14*e := by
    rw [hamming_symm] at r
    linarith [hamming_tri p q v,hamming_tri q u v]
  exact ⟨⟨fun l v h => tri (near.old.1 l v h) (a.old.1 l v h) (b.old.1 l v h),
    fun v w h => tri (near.old.2 v w h) (a.old.2 v w h) (b.old.2 v w h)⟩,
    fun t v w h => tri (near.disk t v w h) (a.disk t v w h) (b.disk t v w h)⟩

end
end Switch.Quantitative
