import ParityStrips.Casts

/-!
Propagate one relation between lowering and creation through every column.
At a good length the empty coordinate determines every other coordinate.
At a bad length the empty and singleton equations force it to vanish.
-/
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips

variable {w : ℕ} {y : K} {a u : Fin w → K}

theorem propagate (hy : y ≠ 0) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (he : adj u + a*u = freq y • u) (n : ℕ) :
    ∃ c : K, wave y (n+1) • lower u (strip a n) + wave y n • create u (strip a n) =
      c • strip a n := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [strip_zero, lower_empty]
    simp [wave,CharTwo.add_self_eq_zero]
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    let v := strip a n
    let s := ∑ i, a i * u i
    have low : lower u (column a v) = column a (create u v) :=
      DFunLike.congr_fun (column_create a u).symm v
    have high : create u (column a v) =
        column a (lower u v + freq y • create u v + s • v) :=
      DFunLike.congr_fun (column_lower a u ha he) v
    refine ⟨c + wave y (n+1)*s, ?_⟩
    rw [strip_next]
    change wave y (n+2) • lower u (column a v) +
      wave y (n+1) • create u (column a v) = _ • column a v
    rw [low, high, ← map_smul (column a), ← map_smul (column a), ← map_add, ← map_smul (column a)]
    congr 1
    rw [← wave_step hy n, add_smul, smul_add, smul_add, smul_smul, smul_smul,
      add_smul c, ← show wave y (n+1) • lower u v + wave y n • create u v = c • v from hc,
      mul_comm (freq y)]
    have kill (x : State (Fin w) K) : x + x = 0 := by
      funext A
      exact CharTwo.add_self_eq_zero _
    generalize wave y (n+1) • lower u v = x
    generalize wave y n • create u v = z
    generalize (wave y (n+1) * freq y) • create u v = b
    generalize (wave y (n+1) * s) • v = d
    calc
      _ = (x + z + d) + (b+b) := by abel
      _ = _ := by rw [kill, add_zero]

theorem empty_create (u : Fin w → K) (v : State (Fin w) K) : create u v ∅ = 0 := by
  simp [create,LinearMap.sum_apply, Finset.sum_apply]

theorem singleton_create (u : Fin w → K) (v : State (Fin w) K) (i : Fin w) :
    create u v {i} = u i * v ∅ := by
  simp [create,LinearMap.sum_apply, Finset.sum_apply]

theorem missing {α c : K} (hα : α ≠ 0) {v : State (Fin w) K} (i : Fin w) (hi : u i ≠ 0)
    (h : α • create u v = c • v) : v ∅ = 0 := by
  by_contra hn
  have hc := congrFun h ∅
  simp [empty_create, hn] at hc
  have he := congrFun h {i}
  simp [hc, singleton_create, hα, hi, hn] at he

variable {L : Form} {t : K}

theorem lower_recover (g : Good L t w) (v : State (Fin w) Bit)
    (A : Finset (Fin w)) (i : Fin w) (hi : i ∉ A)
    (h : lower (row L t) (bit ∘ v) A = 0) : v (insert i A) = 0 := by
  let c : Fin w → Bit := fun j => if j ∈ A then 0 else v (insert j A)
  have eq : synth L t c = 0 := by
    rw [← h]
    simp only [synth, lower, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, D_apply]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ A <;> simp [c,hj,mul_comm]
  have := recover g c i
  simpa [c,hi,eq] using this.symm

theorem determined (g : Good L t w) {v : State (Fin w) Bit} {α β c : K} (hα : α ≠ 0)
    (h : α • lower (row L t) (bit ∘ v) + β • create (row L t) (bit ∘ v) =
      c • (bit ∘ v)) (h0 : v ∅ = 0) : v = 0 := by
  funext A
  change v A = 0
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|⟨i,hi⟩
    · rwa [he]
    let B := A.erase i
    have hb : B ⊂ A := erase_ssubset hi
    have hz : create (row L t) (bit ∘ v) B = 0 := by
      simp only [create, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
        Pi.smul_apply, smul_eq_mul, X_apply]
      apply sum_eq_zero
      intro j _
      have he : B.erase j ⊂ A := lt_of_le_of_lt (erase_subset _ _) hb
      simp [ih _ he]
    have he := congrFun h B
    simp [hz,ih B hb,hα] at he
    simpa [B,insert_erase hi] using lower_recover g v B i (notMem_erase _ _) he

theorem parity (hw : 0 < w) (hy : IsPrimitiveRoot y (2^w+1))
    (g : Good L (freq y) w) (n : ℕ) :
    partition (label L (freq y) (w:=w)) n = 0 ↔ 2^w+1 ∣ n+1 := by
  let b := label L (freq y) (w:=w)
  let r := row L (freq y) (w:=w)
  have ha (i : Fin w) : (bit ∘ b) i = 0 ∨ (bit ∘ b) i = 1 := by
    simp only [Function.comp_apply]
    rcases bits (b i) with h|h <;> simp [h]
  obtain ⟨c,hc⟩ := propagate (hy.ne_zero (Nat.succ_ne_zero _)) ha
    (eigen hw (freq_fixed hy) g) n
  rw [← map_strip] at hc
  constructor
  · intro h
    by_contra hd
    exact strip_nonzero b (fun _ => bits _) n (determined g (mt (wave_zero hy _).mp hd) hc h)
  · intro h
    have hn : wave y n ≠ 0 := by
      rw [Ne, wave_zero hy]
      intro hd
      have hm := (Nat.dvd_add_right hd).mp h
      have := Nat.le_of_dvd (by decide : 0 < 1) hm
      have : 0 < 2^w := by positivity
      omega
    rw [(wave_zero hy _).mpr h, zero_smul, zero_add] at hc
    have hu : r ⟨0,hw⟩ ≠ 0 := by simp [r,row,path]
    have he := missing hn _ hu hc
    apply bit.injective
    rw [map_zero]
    exact he

end ParityStrips
