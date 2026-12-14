import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
namespace AllObstructions
abbrev Table := Fin 5 → Fin 5 → Fin 5 → ℕ

def Lines (x : Table) (m : ℕ) : Prop :=
  (∀ i j, x i j 0 + x i j 1 + x i j 2 + x i j 3 + x i j 4 = m) ∧
  (∀ i k, x i 0 k + x i 1 k + x i 2 k + x i 3 k + x i 4 k = m) ∧
  (∀ j k, x 0 j k + x 1 j k + x 2 j k + x 3 j k + x 4 j k = m)

def ContainsLatin (T : Table) : Prop :=
  ∃ x : Table, Lines x 1 ∧ ∀ i j k, x i j k ≤ T i j k

private theorem step {a b c d e : ℕ} (h : a+b+c+d+e = 1)
    (A : a = 1 → False) (B : b = 1 → False) (C : c = 1 → False)
    (D : d = 1 → False) (E : e = 1 → False) : False := by
  have t : a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 ∨ e = 1 := by omega
  exact t.elim A (fun u => u.elim B (fun v => v.elim C (fun w => w.elim D E)))

private theorem miss {a : ℕ} (h : a ≤ 0) (p : a = 1) : False := by omega

private theorem clash01 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : a = 1) (v : b = 1) : False := by omega
private theorem clash02 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : a = 1) (v : c = 1) : False := by omega
private theorem clash03 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : a = 1) (v : d = 1) : False := by omega
private theorem clash04 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : a = 1) (v : e = 1) : False := by omega
private theorem clash10 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : b = 1) (v : a = 1) : False := by omega
private theorem clash12 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : b = 1) (v : c = 1) : False := by omega
private theorem clash13 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : b = 1) (v : d = 1) : False := by omega
private theorem clash14 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : b = 1) (v : e = 1) : False := by omega
private theorem clash20 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : c = 1) (v : a = 1) : False := by omega
private theorem clash21 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : c = 1) (v : b = 1) : False := by omega
private theorem clash23 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : c = 1) (v : d = 1) : False := by omega
private theorem clash24 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : c = 1) (v : e = 1) : False := by omega
private theorem clash30 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : d = 1) (v : a = 1) : False := by omega
private theorem clash31 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : d = 1) (v : b = 1) : False := by omega
private theorem clash32 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : d = 1) (v : c = 1) : False := by omega
private theorem clash34 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : d = 1) (v : e = 1) : False := by omega
private theorem clash40 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : e = 1) (v : a = 1) : False := by omega
private theorem clash41 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : e = 1) (v : b = 1) : False := by omega
private theorem clash42 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : e = 1) (v : c = 1) : False := by omega
private theorem clash43 {a b c d e : ℕ} (h : a+b+c+d+e = 1) (u : e = 1) (v : d = 1) : False := by omega


-- Class data row 8 (excluding the header)
def case8_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case8_regular_red : Lines case8_red 2 := by unfold Lines; decide

def case8_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case8_regular_blue : Lines case8_blue 3 := by unfold Lines; decide

theorem case8_no_blue : ¬ ContainsLatin case8_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash12 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p6 =>
      step (h.2.2 4 2) (clash34 (h.2.1 0 2) p3) (fun p7 =>
      step (h.1 1 1) (fun p8 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p8) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (fun p9 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p9) (fun p10 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.2 2 1) p11) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash21 (h.2.1 2 2) p12) (miss (a := x 2 1 3) (s 2 1 3)) (fun p13 =>
      step (h.2.1 4 4) (clash24 (h.1 4 0) p6) (clash24 (h.2.2 1 4) p13) (miss (a := x 4 2 4) (s 4 2 4)) (clash14 (h.2.2 3 4) p10) (miss (a := x 4 4 4) (s 4 4 4)))) (clash12 (h.2.2 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.1 4 2) p6) (clash14 (h.2.2 2 3) p9) (miss (a := x 4 2 4) (s 4 2 4)))) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.2 1 1) p1) (clash41 (h.2.1 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 3 4 2) (s 3 4 2)) (clash04 (h.2.1 4 2) p6))) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p9 =>
      step (h.1 3 3) (fun p10 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 1 0) p6) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.1 3 0) p10) (miss (a := x 4 2 0) (s 4 2 0))) (clash13 (h.2.2 3 1) p9) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p7) (clash43 (h.2.1 1 4) p8))) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.2 1 1) p1) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p7 =>
      step (h.1 1 2) (fun p8 =>
      step (h.1 1 1) (clash21 (h.2.1 1 0) p8) (clash01 (h.2.2 1 1) p1) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash12 (h.2.2 1 2) p9) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.2.2 4 4) (clash24 (h.2.1 0 4) p2) (clash34 (h.2.1 1 4) p6) (clash14 (h.2.1 2 4) p10) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p7) (clash01 (h.2.2 2 4) p2)) (clash34 (h.2.1 1 4) p6))) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p7) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p9 =>
      step (h.2.1 2 3) (fun p10 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (clash24 (h.2.2 0 3) p10) (fun p11 =>
      step (h.2.2 3 4) (clash23 (h.2.1 0 4) p2) (clash43 (h.2.1 1 4) p8) (miss (a := x 2 3 4) (s 2 3 4)) (miss (a := x 3 3 4) (s 3 3 4)) (clash03 (h.2.1 4 4) p11))) (miss (a := x 2 1 3) (s 2 1 3)) (clash12 (h.2.2 2 3) p7) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash43 (h.2.1 1 4) p8))) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.2 1 1) p1) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash12 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p6 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (clash02 (h.2.1 4 2) p6) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (fun p8 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (fun p9 =>
      step (h.1 1 1) (fun p10 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p10) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash41 (h.2.2 2 3) p7) (fun p11 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p13 =>
      step (h.1 2 3) (fun p14 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p14) (fun p15 =>
      step (h.2.2 1 1) (clash31 (h.1 0 1) p1) (clash01 (h.2.1 1 1) p5) (clash41 (h.2.1 2 1) p15) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (clash12 (h.2.2 3 3) p12) (miss (a := x 2 3 4) (s 2 3 4))) (clash34 (h.2.1 1 3) p12) (clash01 (h.2.2 4 4) p4)) (clash23 (h.2.1 1 4) p11))) (clash01 (h.2.1 1 1) p5) (clash31 (h.2.2 1 2) p9) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash23 (h.2.2 2 2) p8) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (clash42 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 4 2 4) (s 4 2 4)))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (fun p6 =>
      step (h.2.1 3 3) (fun p7 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash21 (h.1 1 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (clash31 (h.1 3 0) p7) (miss (a := x 4 0 1) (s 4 0 1))) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 4 3) p6)) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash34 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 1 2) (fun p8 =>
      step (h.1 1 1) (clash21 (h.2.1 1 0) p8) (clash01 (h.2.1 1 1) p5) (fun p9 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p9) (clash03 (h.2.2 1 3) p1) (fun p10 =>
      step (h.2.2 2 4) (clash14 (h.1 0 2) p2) (clash42 (h.2.1 1 4) p7) (miss (a := x 2 2 4) (s 2 2 4)) (clash12 (h.2.1 3 4) p10) (miss (a := x 4 2 4) (s 4 2 4)))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash32 (h.2.1 1 3) p6) (clash42 (h.2.1 1 4) p7))) (clash01 (h.2.2 3 4) p3)) (fun p5 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 1 2) (s 4 1 2)) (fun p6 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (clash42 (h.2.2 2 2) p6) (fun p7 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p7) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p10 =>
      step (h.2.1 3 3) (clash43 (h.2.2 0 3) p9) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 3 3) (s 3 3 3)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash31 (h.2.2 4 3) p11) (fun p12 =>
      step (h.1 1 2) (fun p13 =>
      step (h.1 1 1) (clash21 (h.2.1 1 0) p13) (fun p14 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p14) (miss (a := x 1 3 2) (s 1 3 2)) (fun p15 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash12 (h.2.2 1 1) p14) (fun p16 =>
      step (h.1 2 3) (fun p17 =>
      step (h.2.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 2 0) p13) (clash23 (h.2.2 3 0) p17) (clash30 (h.1 3 4) p11)) (miss (a := x 2 3 1) (s 2 3 1)) (clash13 (h.2.1 2 2) p16) (clash23 (h.2.1 2 3) p7) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p8)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash21 (h.2.2 2 3) p7) (clash42 (h.2.1 1 4) p12)))) (miss (a := x 3 0 2) (s 3 0 2)) (clash43 (h.2.2 0 3) p9) (clash23 (h.2.2 0 4) p8)) (clash24 (h.2.2 0 4) p8))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (fun p6 =>
      step (h.2.2 0 2) (clash12 (h.1 0 0) p0) (clash02 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.2 2 1) p8) (fun p9 =>
      step (h.1 3 2) (fun p10 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p10) (fun p11 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p10) (clash34 (h.2.1 3 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p9) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.1 4 2) p7) (clash14 (h.2.2 2 3) p6) (miss (a := x 4 2 4) (s 4 2 4)))) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.2.2 0 0) (clash10 (h.1 0 0) p0) (clash20 (h.1 1 0) p5) (clash30 (h.2.1 2 0) p10) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (clash12 (h.2.2 3 3) p8) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash32 (h.2.1 1 3) p8) (clash01 (h.2.2 2 4) p2)) (clash43 (h.2.1 1 4) p7))) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p8 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p8) (fun p9 =>
      step (h.2.1 2 3) (fun p10 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p10) (fun p11 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p9) (fun p12 =>
      step (h.2.1 4 3) (clash24 (h.2.2 0 3) p10) (clash34 (h.2.2 1 3) p12) (clash14 (h.2.2 2 3) p6) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash01 (h.2.1 3 4) p11))) (miss (a := x 2 1 3) (s 2 1 3)) (clash12 (h.2.2 2 3) p6) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash43 (h.2.1 1 4) p7))) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 3 2) (clash13 (h.2.2 2 0) p9) (miss (a := x 3 2 1) (s 3 2 1)) (fun p10 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 1 2) (s 4 1 2)) (clash34 (h.2.2 2 2) p10) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p8) (clash01 (h.2.2 2 4) p2)) (clash34 (h.2.1 1 4) p7))) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 0 2) (clash12 (h.1 0 0) p0) (clash02 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p6 =>
      step (h.2.1 4 3) (clash23 (h.1 4 0) p6) (clash04 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash41 (h.2.2 2 3) p7) (fun p8 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p10 =>
      step (h.1 2 4) (fun p11 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p11) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p12 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p13 =>
      step (h.2.2 1 1) (clash01 (h.2.1 0 1) p0) (clash31 (h.2.1 1 1) p13) (clash21 (h.2.1 2 1) p10) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 1 3 2) (s 1 3 2)) (clash21 (h.2.2 3 3) p12) (clash23 (h.2.1 1 4) p8)) (miss (a := x 2 3 4) (s 2 3 4))) (clash24 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash32 (h.2.2 2 2) p9) (clash42 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash13 (h.2.2 2 4) p8))) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3)))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash21 (h.2.1 3 2) p10) (clash03 (h.2.2 1 3) p1) (fun p11 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p9) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (clash34 (h.2.2 1 4) p11))) (miss (a := x 3 2 3) (s 3 2 3)) (clash13 (h.2.2 2 4) p7)) (clash31 (h.2.1 1 1) p8) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash43 (h.2.1 1 3) p6) (clash23 (h.2.1 1 4) p7))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 2) (clash02 (h.1 1 0) p5) (fun p6 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p6) (clash03 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (fun p9 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p9) (fun p10 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p10) (clash34 (h.2.2 1 4) p7) (miss (a := x 4 2 4) (s 4 2 4)) (clash04 (h.2.2 3 4) p3) (miss (a := x 4 4 4) (s 4 4 4)))) (clash10 (h.2.1 3 4) p7)) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (clash32 (h.2.2 1 4) p7))) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 4 2) p4)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.2.1 1 0) (clash20 (h.1 1 0) p5) (fun p6 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p6) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash12 (h.2.1 3 2) p8) (miss (a := x 3 2 3) (s 3 2 3)) (fun p10 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (fun p11 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p11) (fun p13 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.1 2 1) p9) (fun p14 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 1 2) (s 4 1 2)) (clash24 (h.2.2 2 2) p14) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (clash12 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4)))) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p11) (clash01 (h.2.2 3 4) p3)) (clash31 (h.2.2 2 4) p10))) (clash32 (h.2.2 1 2) p8) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p7)) (clash03 (h.2.2 1 3) p1) (clash43 (h.2.2 1 4) p7))) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 4 0) (s 1 4 0))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash01 (h.1 1 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (fun p6 =>
      step (h.2.2 2 0) (clash12 (h.2.1 0 0) p3) (clash02 (h.2.1 1 0) p5) (miss (a := x 2 2 0) (s 2 2 0)) (fun p7 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p7) (clash03 (h.2.1 3 1) p6) (fun p8 =>
      step (h.1 2 3) (fun p9 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p9) (fun p10 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p7) (clash04 (h.2.1 3 1) p6) (miss (a := x 3 4 2) (s 3 4 2)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p12 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p13 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p13) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p14 =>
      step (h.2.2 2 4) (clash42 (h.2.1 0 4) p2) (clash32 (h.2.1 1 4) p14) (miss (a := x 2 2 4) (s 2 2 4)) (clash04 (h.1 3 2) p7) (miss (a := x 4 2 4) (s 4 2 4)))) (clash41 (h.2.1 1 2) p12) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash31 (h.2.2 4 3) p11) (clash01 (h.2.2 4 4) p2)) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 2 3 1) (s 2 3 1)) (clash32 (h.2.2 3 2) p8) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 4 2 0) (s 4 2 0))) (miss (a := x 4 0 1) (s 4 0 1))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (clash01 (h.2.1 1 1) p5) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.1 1 0) p5) (fun p10 =>
      step (h.1 2 3) (clash03 (h.2.1 2 0) p10) (miss (a := x 2 3 1) (s 2 3 1)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash32 (h.2.1 2 2) p11) (fun p12 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p10) (fun p13 =>
      step (h.2.2 1 1) (clash01 (h.1 0 1) p3) (clash01 (h.2.1 1 1) p5) (clash41 (h.2.1 2 1) p13) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p8) (clash32 (h.2.1 1 4) p7)) (clash01 (h.2.2 4 4) p2))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash01 (h.2.2 1 1) p3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p7) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p11 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p6) (fun p12 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (fun p13 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p15) (miss (a := x 2 3 1) (s 2 3 1)) (fun p16 =>
      step (h.1 3 3) (fun p17 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p15) (fun p18 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash24 (h.2.2 2 1) p14) (clash14 (h.2.2 3 1) p9) (clash34 (h.2.2 4 1) p18)) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p7) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 3 1) p9) (clash23 (h.2.1 3 2) p13) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash24 (h.2.1 2 1) p14) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash32 (h.2.2 2 2) p13) (clash02 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash13 (h.2.2 2 4) p8)) (clash23 (h.2.2 1 4) p10)) (clash10 (h.2.1 2 4) p10))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (clash23 (h.2.1 1 4) p8))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.2.1 2 3) (fun p10 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.1 1 0) p5) (clash30 (h.1 2 0) p10) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (miss (a := x 2 1 3) (s 2 1 3)) (clash12 (h.2.2 2 3) p7) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 4 3) (s 2 4 3))) (clash01 (h.2.2 1 1) p3) (clash41 (h.2.1 1 2) p8) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash24 (h.2.1 1 3) p7) (clash01 (h.2.2 4 4) p2)) (clash32 (h.2.1 1 4) p6))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash01 (h.1 1 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (fun p6 =>
      step (h.1 3 4) (fun p7 =>
      step (h.2.2 2 0) (clash12 (h.2.1 0 0) p3) (clash02 (h.2.1 1 0) p5) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.1 3 0) p7) (miss (a := x 4 2 0) (s 4 2 0))) (clash04 (h.2.1 3 1) p6) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 4 0 1) (s 4 0 1))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (clash01 (h.2.1 1 1) p5) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (clash01 (h.2.2 4 3) p2) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.1 1 0) p5) (fun p10 =>
      step (h.1 2 3) (clash03 (h.2.1 2 0) p10) (miss (a := x 2 3 1) (s 2 3 1)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash32 (h.2.1 2 2) p11) (fun p12 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p10) (fun p13 =>
      step (h.2.2 1 1) (clash01 (h.1 0 1) p3) (clash01 (h.2.1 1 1) p5) (clash41 (h.2.1 2 1) p13) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p8)) (miss (a := x 2 2 4) (s 2 2 4))) (clash12 (h.2.2 3 3) p7) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash32 (h.2.1 1 3) p7) (clash42 (h.2.1 1 4) p8))) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash01 (h.2.2 1 1) p3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p11 =>
      step (h.2.2 3 3) (clash43 (h.1 0 3) p1) (clash23 (h.2.1 1 3) p8) (clash03 (h.2.1 2 3) p11) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 4 3 3) (s 4 3 3))) (clash10 (h.2.1 2 4) p10))) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p8) (clash01 (h.2.2 3 4) p1)) (clash42 (h.2.1 1 4) p7))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash32 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (fun p10 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 1 2) (s 4 1 2)) (clash34 (h.2.2 2 2) p10) (miss (a := x 4 3 2) (s 4 3 2)) (clash14 (h.2.2 4 2) p8)) (miss (a := x 3 2 3) (s 3 2 3)) (clash13 (h.2.2 2 4) p7)) (clash01 (h.2.2 1 1) p3) (clash41 (h.2.1 1 2) p8) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p7))) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case8_partition : ∀ i j k, case8_red i j k + case8_blue i j k = 1 := by decide


def case8_twice (i j k : Fin 5) : ℕ :=
  (([0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case8_degree_two : Lines case8_twice 2 ∧ (∀ i j k, case8_twice i j k ≤ 2 * case8_blue i j k) ∧ (∀ i j k, case8_twice i j k = 2 ↔ i = 4 ∧ j = 2 ∧ k = 3) := by unfold Lines; decide

-- Class data row 122 (excluding the header)
def case122_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case122_regular_red : Lines case122_red 2 := by unfold Lines; decide

theorem case122_no_red : ¬ ContainsLatin case122_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p3 =>
      step (h.2.2 2 3) (clash02 (h.2.1 0 3) p0) (clash12 (h.2.1 1 3) p3) (miss (a := x 2 2 3) (s 2 2 3)) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 4 2 3) (s 4 2 3))) (clash01 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p4 =>
      step (h.1 1 3) (fun p5 =>
      step (h.1 1 4) (clash34 (h.2.1 1 0) p5) (clash24 (h.2.1 1 1) p4) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (miss (a := x 1 3 1) (s 1 3 1)) (clash03 (h.2.1 1 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 2 2) (s 1 2 2)) (clash01 (h.2.2 2 3) p2) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case122_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case122_regular_blue : Lines case122_blue 3 := by unfold Lines; decide

theorem case122_no_blue : ¬ ContainsLatin case122_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 1 3) (clash13 (h.1 1 0) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p6 =>
      step (h.2.1 1 4) (miss (a := x 1 0 4) (s 1 0 4)) (miss (a := x 1 1 4) (s 1 1 4)) (clash01 (h.2.2 2 4) p2) (clash34 (h.1 1 3) p6) (fun p7 =>
      step (h.2.2 3 4) (clash23 (h.2.1 0 4) p2) (clash34 (h.1 1 3) p6) (miss (a := x 2 3 4) (s 2 3 4)) (fun p8 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (fun p9 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (miss (a := x 3 1 2) (s 3 1 2)) (fun p10 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p11 =>
      step (h.1 3 4) (fun p12 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p12) (fun p13 =>
      step (h.1 2 3) (fun p14 =>
      step (h.1 2 2) (clash32 (h.2.1 2 0) p14) (clash32 (h.2.2 2 1) p11) (miss (a := x 2 2 2) (s 2 2 2)) (fun p15 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash32 (h.2.2 0 2) p9) (clash20 (h.2.1 2 3) p15) (fun p16 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p17 =>
      step (h.1 1 1) (fun p18 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash14 (h.2.2 1 0) p18) (miss (a := x 4 2 0) (s 4 2 0)) (clash24 (h.2.2 3 0) p14) (clash34 (h.2.2 4 0) p12)) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.2 1 2) p17) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash32 (h.2.2 1 3) p10) (clash01 (h.2.1 2 4) p16))) (miss (a := x 2 2 4) (s 2 2 4))) (clash43 (h.2.1 2 1) p13) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (clash24 (h.2.1 3 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (clash02 (h.2.1 3 2) p9) (clash12 (h.2.1 3 3) p10) (miss (a := x 3 2 4) (s 3 2 4))) (clash31 (h.2.1 3 4) p8)) (miss (a := x 3 0 3) (s 3 0 3)) (clash30 (h.2.1 3 4) p8)) (miss (a := x 4 3 4) (s 4 3 4)))) (clash01 (h.2.2 4 3) p4)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.2.1 1 1) (clash31 (h.1 1 0) p5) (clash01 (h.2.2 1 1) p1) (miss (a := x 1 2 1) (s 1 2 1)) (fun p6 =>
      step (h.1 2 3) (fun p7 =>
      step (h.1 3 3) (clash23 (h.2.2 3 0) p7) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (fun p8 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash32 (h.2.2 0 2) p9) (clash12 (h.2.2 0 3) p5) (fun p10 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p7) (fun p11 =>
      step (h.1 2 2) (clash32 (h.2.1 2 0) p7) (clash42 (h.2.1 2 1) p11) (miss (a := x 2 2 2) (s 2 2 2)) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p13 =>
      step (h.1 1 1) (fun p14 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 1 0) p14) (clash32 (h.2.1 2 0) p7) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 4 2 0) (s 4 2 0))) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.2 1 2) p13) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash21 (h.2.1 2 3) p12) (clash01 (h.2.1 2 4) p10)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p10))) (miss (a := x 3 0 3) (s 3 0 3)) (clash30 (h.2.1 3 4) p8))) (clash12 (h.2.2 3 1) p6) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 4 1) (s 1 4 1))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p7 =>
      step (h.2.2 4 4) (clash24 (h.2.1 0 4) p2) (clash34 (h.2.1 1 4) p6) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p9) (miss (a := x 1 2 1) (s 1 2 1)) (fun p10 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 2 2) p10) (fun p11 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p12 =>
      step (h.1 2 2) (fun p13 =>
      step (h.1 3 4) (fun p14 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p14) (miss (a := x 3 3 1) (s 3 3 1)) (fun p15 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p13) (fun p16 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (clash30 (h.2.1 3 2) p15) (miss (a := x 3 0 3) (s 3 0 3)) (fun p17 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash14 (h.2.2 0 1) p5) (miss (a := x 4 0 2) (s 4 0 2)) (clash20 (h.2.1 4 3) p11) (clash34 (h.2.2 0 4) p17))) (clash32 (h.2.2 3 2) p15) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p6)) (clash24 (h.2.1 3 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p7) (miss (a := x 3 4 4) (s 3 4 4))) (clash32 (h.2.2 2 1) p12) (miss (a := x 2 2 2) (s 2 2 2)) (clash42 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (clash13 (h.2.2 2 2) p10) (clash43 (h.2.2 2 3) p11) (miss (a := x 3 2 4) (s 3 2 4))) (clash04 (h.2.2 2 4) p2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.2 1 1) p1) (fun p9 =>
      step (h.1 1 2) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p9) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p12 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p10) (fun p13 =>
      step (h.1 2 3) (fun p14 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (clash23 (h.2.2 0 2) p12) (miss (a := x 3 0 3) (s 3 0 3)) (fun p15 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (miss (a := x 3 1 2) (s 3 1 2)) (clash23 (h.2.2 1 3) p11) (clash01 (h.2.1 3 4) p15))) (clash23 (h.2.1 2 1) p13) (clash03 (h.2.1 2 2) p12) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 2) (s 2 2 2)) (clash12 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (clash10 (h.2.1 2 3) p11) (clash40 (h.2.1 2 4) p8)) (clash41 (h.2.1 2 4) p8)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p9) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4))) (clash34 (h.2.1 1 4) p6))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p7 =>
      step (h.1 4 3) (fun p8 =>
      step (h.1 2 3) (clash42 (h.2.2 3 0) p8) (clash12 (h.2.2 3 1) p7) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash30 (h.2.1 2 2) p9) (clash12 (h.2.2 0 3) p5) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p9) (fun p11 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (fun p12 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (miss (a := x 3 1 2) (s 3 1 2)) (clash23 (h.2.2 1 3) p11) (fun p13 =>
      step (h.1 3 3) (clash43 (h.2.2 3 0) p8) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 3 2) p9) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.1 3 4) p13))) (miss (a := x 3 0 3) (s 3 0 3)) (clash23 (h.2.2 0 4) p10)) (clash01 (h.2.1 2 4) p10))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash14 (h.2.2 3 1) p7) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash43 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.2 1 1) (clash31 (h.1 0 1) p1) (clash01 (h.2.1 1 1) p5) (miss (a := x 2 1 1) (s 2 1 1)) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 1 0) p7) (fun p8 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p8) (fun p9 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p8) (clash34 (h.2.1 2 1) p9) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 4 2 0) (s 4 2 0))) (clash01 (h.2.1 1 1) p5) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p7) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash43 (h.2.1 1 3) p8) (fun p9 =>
      step (h.1 1 2) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (clash02 (h.2.2 1 3) p1) (fun p11 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p10) (clash02 (h.2.2 2 1) p2) (miss (a := x 2 2 2) (s 2 2 2)) (fun p12 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (clash03 (h.2.2 1 3) p1) (clash23 (h.2.2 2 3) p12) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 4 3) p8)) (miss (a := x 2 2 4) (s 2 2 4)))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p7) (miss (a := x 1 2 3) (s 1 2 3)) (clash32 (h.2.1 1 4) p9))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (clash02 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (fun p8 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 3 2) p8) (miss (a := x 3 0 3) (s 3 0 3)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash01 (h.2.1 2 2) p10) (clash02 (h.2.2 1 3) p1) (fun p11 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p12 =>
      step (h.1 1 1) (fun p13 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 1 0) p13) (clash30 (h.1 2 2) p7) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 4 2 0) (s 4 2 0))) (clash31 (h.2.2 1 1) p12) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 3 1 2) (s 3 1 2)) (clash03 (h.2.2 1 3) p1) (clash01 (h.2.1 3 4) p9))) (clash12 (h.2.2 0 3) p5) (clash32 (h.2.2 0 4) p9))) (clash23 (h.2.2 2 3) p7) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 4 3) (s 2 4 3))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash34 (h.2.1 1 3) p6) (fun p7 =>
      step (h.2.2 1 1) (clash31 (h.1 0 1) p1) (clash01 (h.2.1 1 1) p5) (miss (a := x 2 1 1) (s 2 1 1)) (fun p8 =>
      step (h.2.1 3 4) (fun p9 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash14 (h.2.2 0 1) p5) (miss (a := x 4 0 2) (s 4 0 2)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash01 (h.2.1 2 2) p11) (clash02 (h.2.2 1 3) p1) (fun p12 =>
      step (h.2.1 2 3) (clash42 (h.2.2 0 3) p10) (clash02 (h.2.2 1 3) p1) (fun p13 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (fun p14 =>
      step (h.2.2 3 2) (clash42 (h.1 0 3) p3) (miss (a := x 1 3 2) (s 1 3 2)) (clash03 (h.2.1 2 2) p11) (clash23 (h.2.1 3 2) p14) (miss (a := x 4 3 2) (s 4 3 2))) (clash23 (h.2.2 2 3) p13) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 4 3) (s 2 4 3)))) (clash42 (h.2.2 0 3) p10) (clash32 (h.2.2 0 4) p9)) (clash34 (h.2.2 0 4) p9)) (clash14 (h.1 3 1) p8) (miss (a := x 3 2 4) (s 3 2 4)) (clash03 (h.2.2 3 4) p3) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 4 1 1) (s 4 1 1)))) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p7 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p2) (clash12 (h.2.2 3 1) p6) (fun p8 =>
      step (h.1 4 4) (fun p9 =>
      step (h.1 3 4) (clash43 (h.2.2 4 0) p9) (clash23 (h.2.2 4 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (fun p10 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (fun p11 =>
      step (h.1 1 2) (fun p12 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash21 (h.2.1 1 0) p12) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (clash41 (h.2.1 4 0) p9)) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p11) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p7)) (clash42 (h.2.1 3 3) p10) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 4 4) (s 3 4 4))) (clash24 (h.2.2 4 1) p8) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))))) (miss (a := x 1 3 2) (s 1 3 2)) (clash03 (h.2.1 1 3) p5) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (miss (a := x 1 2 1) (s 1 2 1)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p6) (clash01 (h.2.2 4 3) p4) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (fun p9 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 2 2) p6) (fun p10 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p11 =>
      step (h.1 2 2) (fun p12 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p12) (fun p13 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p12) (clash34 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p8)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash32 (h.2.2 2 1) p11) (miss (a := x 2 2 2) (s 2 2 2)) (clash42 (h.2.2 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (clash13 (h.2.2 2 2) p6) (clash43 (h.2.2 2 3) p10) (miss (a := x 3 2 4) (s 3 2 4))) (clash04 (h.2.2 2 4) p2)) (clash43 (h.2.1 1 4) p8))) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p5) (fun p6 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p7 =>
      step (h.1 3 0) (fun p8 =>
      step (h.1 3 3) (clash03 (h.2.1 3 0) p8) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (fun p9 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p10 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p10) (fun p11 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 1 2) p11) (miss (a := x 4 1 3) (s 4 1 3)) (clash01 (h.2.1 4 4) p6)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash03 (h.2.1 1 3) p5) (clash31 (h.2.2 3 4) p9))) (miss (a := x 3 0 1) (s 3 0 1)) (clash23 (h.2.2 0 2) p7) (miss (a := x 3 0 3) (s 3 0 3)) (clash43 (h.2.2 0 4) p6)) (clash12 (h.2.2 0 3) p5) (clash42 (h.2.2 0 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (miss (a := x 1 2 1) (s 1 2 1)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p9 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 2 2) p6) (fun p10 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p11 =>
      step (h.1 2 2) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p13) (miss (a := x 3 3 1) (s 3 3 1)) (fun p14 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p12) (fun p15 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p12) (clash34 (h.2.1 2 1) p15) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p16 =>
      step (h.1 3 0) (clash13 (h.2.2 0 0) p5) (miss (a := x 3 0 1) (s 3 0 1)) (clash30 (h.2.1 3 2) p14) (miss (a := x 3 0 3) (s 3 0 3)) (fun p17 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (clash20 (h.2.1 4 3) p10) (clash34 (h.2.2 0 4) p17)))) (clash32 (h.2.2 3 2) p14) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p8)) (clash24 (h.2.1 3 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p9) (miss (a := x 3 4 4) (s 3 4 4))) (clash32 (h.2.2 2 1) p11) (miss (a := x 2 2 2) (s 2 2 2)) (clash42 (h.2.2 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (clash13 (h.2.2 2 2) p6) (clash43 (h.2.2 2 3) p10) (miss (a := x 3 2 4) (s 3 2 4))) (clash04 (h.2.2 2 4) p2)) (clash34 (h.2.1 1 4) p8))) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p7 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p7) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p5) (fun p10 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 1 2) p8) (miss (a := x 4 1 3) (s 4 1 3)) (clash01 (h.2.1 4 4) p10))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p8) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash43 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 1 0) (clash30 (h.1 0 1) p1) (clash01 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p7) (miss (a := x 3 1 2) (s 3 1 2)) (clash03 (h.2.2 1 3) p1) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p9 =>
      step (h.1 3 0) (clash13 (h.2.2 0 0) p5) (miss (a := x 3 0 1) (s 3 0 1)) (fun p10 =>
      step (h.1 3 3) (fun p11 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p11) (fun p12 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (clash32 (h.2.1 2 1) p12) (miss (a := x 2 2 2) (s 2 2 2)) (fun p13 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash10 (h.2.1 2 2) p9) (clash20 (h.2.1 2 3) p13) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p16 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p11) (clash24 (h.2.1 3 1) p16) (miss (a := x 3 4 2) (s 3 4 2)) (fun p17 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p18 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p18) (miss (a := x 1 2 3) (s 1 2 3)) (fun p19 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p14) (clash04 (h.1 4 1) p6) (clash14 (h.2.2 2 4) p19) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash31 (h.2.2 4 3) p17) (clash01 (h.2.2 4 4) p4)) (miss (a := x 3 4 4) (s 3 4 4))) (clash02 (h.2.1 3 2) p10) (clash23 (h.2.2 2 3) p13) (miss (a := x 3 2 4) (s 3 2 4))) (clash34 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4))) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.1 3 4) p8)) (miss (a := x 3 0 3) (s 3 0 3)) (clash10 (h.2.1 3 4) p8)) (clash02 (h.2.2 1 3) p1) (clash32 (h.2.2 1 4) p8))) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p7) (miss (a := x 1 2 3) (s 1 2 3)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p7) (fun p9 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (clash02 (h.2.2 1 3) p1) (fun p11 =>
      step (h.1 2 3) (fun p12 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p12) (fun p13 =>
      step (h.2.1 4 1) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 3 1) p10) (clash24 (h.2.2 4 1) p13)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash12 (h.2.2 3 1) p10) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4)))) (miss (a := x 1 3 2) (s 1 3 2)) (clash43 (h.2.1 1 3) p9) (clash23 (h.2.1 1 4) p8)) (clash01 (h.2.2 4 4) p4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p10) (fun p11 =>
      step (h.2.1 4 1) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 3 1) p8) (clash24 (h.2.2 4 1) p11)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash12 (h.2.2 3 1) p8) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash31 (h.2.1 1 1) p8) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash03 (h.2.1 1 3) p5) (clash23 (h.2.1 1 4) p7))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 1 0) (clash30 (h.1 0 1) p1) (clash01 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p6 =>
      step (h.1 4 4) (clash14 (h.2.1 4 0) p6) (fun p7 =>
      step (h.1 4 3) (clash13 (h.2.1 4 0) p6) (clash43 (h.2.1 4 1) p7) (miss (a := x 4 3 2) (s 4 3 2)) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p9 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash31 (h.2.1 1 1) p9) (fun p10 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p10) (miss (a := x 1 2 3) (s 1 2 3)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p10) (clash02 (h.2.2 1 3) p1) (fun p13 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p3) (clash24 (h.2.1 1 4) p11) (clash14 (h.2.1 2 4) p13) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash24 (h.2.1 1 4) p11))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash41 (h.2.2 3 3) p8) (clash01 (h.2.2 3 4) p3)) (miss (a := x 4 3 4) (s 4 3 4))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p5) (fun p10 =>
      step (h.2.2 2 4) (clash04 (h.1 0 2) p2) (clash42 (h.2.1 1 4) p7) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 3 2 4) (s 3 2 4)) (clash02 (h.2.1 4 4) p10))) (clash31 (h.2.1 1 1) p6) (clash21 (h.2.1 1 2) p8) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p7))) (miss (a := x 1 3 2) (s 1 3 2)) (clash03 (h.2.1 1 3) p5) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p6 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 1 1) p5) (clash03 (h.2.2 2 1) p4) (miss (a := x 3 3 1) (s 3 3 1)) (fun p7 =>
      step (h.1 2 4) (fun p8 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p8) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash20 (h.2.1 2 3) p9) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p11 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p8) (fun p12 =>
      step (h.1 3 0) (fun p13 =>
      step (h.1 1 0) (clash31 (h.2.2 0 0) p13) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (fun p14 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p14) (miss (a := x 4 1 3) (s 4 1 3)) (clash24 (h.2.2 2 3) p9) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (miss (a := x 3 0 3) (s 3 0 3)) (clash23 (h.2.2 0 4) p10)) (clash13 (h.2.1 2 2) p11) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash21 (h.2.1 2 3) p9) (clash01 (h.2.1 2 4) p10))) (miss (a := x 2 2 4) (s 2 2 4))) (clash32 (h.2.2 4 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 1 2) p5) (miss (a := x 4 1 3) (s 4 1 3)) (fun p7 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p5) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash10 (h.2.1 2 3) p8) (fun p9 =>
      step (h.1 2 2) (fun p10 =>
      step (h.1 1 2) (clash21 (h.2.2 2 0) p10) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p11 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p12 =>
      step (h.1 1 0) (fun p13 =>
      step (h.1 3 0) (clash13 (h.2.2 0 0) p13) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (miss (a := x 3 0 3) (s 3 0 3)) (clash23 (h.2.2 0 4) p9)) (clash30 (h.2.1 1 1) p12) (miss (a := x 1 0 2) (s 1 0 2)) (clash40 (h.2.1 1 3) p6) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (clash23 (h.2.1 1 4) p11))) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (clash12 (h.2.1 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4)))) (clash42 (h.2.2 1 4) p7))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.2.1 1 0) p5) (miss (a := x 2 0 0) (s 2 0 0)) (fun p6 =>
      step (h.1 1 0) (clash10 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p8 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p9) (fun p10 =>
      step (h.1 3 3) (clash03 (h.2.1 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (fun p11 =>
      step (h.1 3 4) (clash04 (h.2.1 3 0) p6) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p13) (fun p14 =>
      step (h.2.1 4 1) (clash14 (h.2.2 0 1) p7) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash24 (h.2.2 3 1) p14) (clash34 (h.2.2 4 1) p12)) (clash32 (h.2.2 3 2) p11) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash32 (h.2.2 4 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p10) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p8)) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash32 (h.2.1 1 4) p8))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p8 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p8) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p7) (fun p11 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (fun p12 =>
      step (h.1 4 3) (fun p13 =>
      step (h.1 4 4) (clash34 (h.2.1 4 0) p13) (clash04 (h.2.1 4 1) p12) (clash14 (h.2.2 4 2) p8) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash14 (h.2.2 3 1) p10) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p7) (clash24 (h.2.2 0 4) p11))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (clash23 (h.2.1 1 4) p9))) (clash04 (h.2.1 1 3) p7) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 4 0 0) (s 4 0 0))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (fun p8 =>
      step (h.1 1 0) (fun p9 =>
      step (h.1 3 0) (clash13 (h.2.2 0 0) p9) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (miss (a := x 3 0 3) (s 3 0 3)) (fun p10 =>
      step (h.2.2 3 4) (clash34 (h.1 0 3) p1) (clash23 (h.2.1 1 4) p6) (miss (a := x 2 3 4) (s 2 3 4)) (clash03 (h.2.1 3 4) p10) (miss (a := x 4 3 4) (s 4 3 4)))) (clash30 (h.2.1 1 1) p7) (miss (a := x 1 0 2) (s 1 0 2)) (clash40 (h.2.1 1 3) p8) (miss (a := x 1 0 4) (s 1 0 4))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (clash23 (h.2.1 1 4) p6))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p6 =>
      step (h.1 1 0) (fun p7 =>
      step (h.1 3 0) (clash13 (h.2.2 0 0) p7) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (miss (a := x 3 0 3) (s 3 0 3)) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p9 =>
      step (h.1 2 2) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p5) (miss (a := x 3 1 2) (s 3 1 2)) (fun p11 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p4) (fun p12 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p7) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p12) (miss (a := x 1 2 3) (s 1 2 3)) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p14 =>
      step (h.1 3 3) (fun p15 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p15) (fun p16 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p10) (clash32 (h.2.2 4 1) p16) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p17 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p18 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 1 2) p18) (clash34 (h.2.2 2 2) p12) (miss (a := x 4 3 2) (s 4 3 2)) (clash14 (h.2.2 4 2) p14)) (clash01 (h.2.1 2 3) p9) (clash41 (h.2.1 2 4) p17))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.1 3 2) p12) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p13))) (clash12 (h.2.1 3 3) p11) (miss (a := x 3 2 4) (s 3 2 4))) (clash01 (h.2.1 3 4) p8)) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (clash02 (h.2.1 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash32 (h.2.2 0 4) p8))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (clash30 (h.2.1 1 3) p6) (miss (a := x 1 0 4) (s 1 0 4))) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p7) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash20 (h.2.1 2 3) p8) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p5) (clash21 (h.2.1 2 3) p8) (clash01 (h.2.1 2 4) p9))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.2.1 1 0) p5) (miss (a := x 2 0 0) (s 2 0 0)) (fun p6 =>
      step (h.1 3 3) (clash03 (h.2.1 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (fun p7 =>
      step (h.1 3 4) (clash04 (h.2.1 3 0) p6) (fun p8 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash42 (h.2.1 3 1) p8) (clash32 (h.2.1 3 2) p7) (fun p9 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (fun p10 =>
      step (h.1 2 3) (fun p11 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p11) (clash32 (h.2.2 4 1) p8) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p13 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p13) (miss (a := x 1 2 3) (s 1 2 3)) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p15 =>
      step (h.2.2 1 3) (clash41 (h.2.1 0 3) p2) (miss (a := x 1 1 3) (s 1 1 3)) (clash01 (h.2.1 2 3) p15) (clash21 (h.2.1 3 3) p9) (miss (a := x 4 1 3) (s 4 1 3))) (clash40 (h.2.1 2 4) p12))) (clash01 (h.2.2 4 3) p2) (clash21 (h.2.2 4 4) p12))) (clash23 (h.2.1 2 1) p10) (clash32 (h.2.2 3 2) p7) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 2) (s 2 2 2)) (clash32 (h.2.2 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (miss (a := x 4 0 0) (s 4 0 0))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p6))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case122_partition : ∀ i j k, case122_red i j k + case122_blue i j k = 1 := by decide


def case122_twice (i j k : Fin 5) : ℕ :=
  (([1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case122_degree_two : Lines case122_twice 2 ∧ (∀ i j k, case122_twice i j k ≤ 2 * case122_blue i j k) ∧ (∀ i j k, case122_twice i j k = 2 ↔ i = 2 ∧ j = 2 ∧ k = 3) := by unfold Lines; decide

-- Class data row 150 (excluding the header)
def case150_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case150_regular_red : Lines case150_red 2 := by unfold Lines; decide

theorem case150_no_red : ¬ ContainsLatin case150_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (fun p3 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p4 =>
      step (h.1 1 3) (fun p5 =>
      step (h.1 0 3) (clash10 (h.2.2 3 0) p5) (fun p6 =>
      step (h.1 0 4) (fun p7 =>
      step (h.1 1 4) (clash34 (h.2.1 1 0) p5) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash42 (h.2.1 1 1) p8) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p10 =>
      step (h.1 2 2) (fun p11 =>
      step (h.1 4 2) (clash24 (h.2.2 2 0) p11) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (clash14 (h.2.2 2 4) p9)) (miss (a := x 2 2 1) (s 2 2 1)) (clash02 (h.2.2 2 2) p1) (miss (a := x 2 2 3) (s 2 2 3)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 1 2) (s 2 1 2)) (clash12 (h.2.2 1 3) p4) (miss (a := x 2 1 4) (s 2 1 4)))) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash34 (h.2.1 0 1) p6) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 1 3 1) (s 1 3 1)) (clash03 (h.2.1 1 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (miss (a := x 1 3 4) (s 1 3 4))) (clash01 (h.2.2 1 4) p2)) (clash01 (h.2.2 0 3) p0) (miss (a := x 1 0 4) (s 1 0 4)))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 2 0) (fun p3 =>
      step (h.1 2 2) (clash02 (h.2.1 2 0) p3) (miss (a := x 2 2 1) (s 2 2 1)) (fun p4 =>
      step (h.1 2 4) (miss (a := x 2 4 0) (s 2 4 0)) (miss (a := x 2 4 1) (s 2 4 1)) (clash24 (h.2.1 2 2) p4) (fun p5 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p6 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash13 (h.2.1 2 1) p6) (miss (a := x 2 3 2) (s 2 3 2)) (miss (a := x 2 3 3) (s 2 3 3)) (fun p7 =>
      step (h.1 3 0) (clash23 (h.2.2 0 0) p3) (fun p8 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash02 (h.2.1 3 1) p8) (miss (a := x 3 2 2) (s 3 2 2)) (clash03 (h.2.2 2 3) p2) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 0 4) (s 3 0 4)))) (miss (a := x 2 1 2) (s 2 1 2)) (clash41 (h.2.1 2 3) p5) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 2 4 4) (s 2 4 4))) (miss (a := x 2 2 3) (s 2 2 3)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (clash02 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case150_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case150_regular_blue : Lines case150_blue 3 := by unfold Lines; decide

theorem case150_no_blue : ¬ ContainsLatin case150_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 1 0) p6) (miss (a := x 2 2 0) (s 2 2 0)) (fun p7 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p7) (fun p8 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p7) (clash34 (h.2.1 3 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 4 2 0) (s 4 2 0))) (clash01 (h.2.2 1 1) p1) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (clash01 (h.2.2 4 3) p4) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash20 (h.1 1 1) p6) (clash31 (h.2.1 2 0) p10) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 4 1 0) (s 4 1 0))) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (clash12 (h.2.2 3 3) p8) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (clash32 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash43 (h.2.1 1 4) p7))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p7) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p6) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p10 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash41 (h.1 1 0) p5) (clash20 (h.2.1 2 1) p10) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (miss (a := x 2 2 2) (s 2 2 2)) (clash12 (h.2.2 2 3) p8) (clash02 (h.2.2 2 4) p2)) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p8) (clash03 (h.2.1 1 4) p5)) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 1 1) p1) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 3) p4) (clash04 (h.2.1 1 4) p5))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p7 =>
      step (h.2.2 4 4) (clash24 (h.2.1 0 4) p2) (clash34 (h.2.1 1 4) p6) (fun p8 =>
      step (h.2.1 2 1) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 1 1) (s 2 1 1)) (fun p9 =>
      step (h.2.1 2 3) (fun p10 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 0 3) p10) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p12 =>
      step (h.1 3 2) (fun p13 =>
      step (h.1 1 2) (clash31 (h.2.2 2 0) p13) (miss (a := x 1 2 1) (s 1 2 1)) (fun p14 =>
      step (h.1 1 1) (fun p15 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p15) (miss (a := x 2 1 1) (s 2 1 1)) (fun p16 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 1 2) p16) (clash14 (h.2.2 2 2) p14) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 2 1 3) (s 2 1 3)) (clash41 (h.2.1 2 4) p8)) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.1 1 2) p14) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash42 (h.2.1 1 3) p7) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash02 (h.2.1 3 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash23 (h.2.2 0 3) p10) (clash43 (h.2.2 0 4) p11))) (miss (a := x 2 1 3) (s 2 1 3)) (clash13 (h.1 2 2) p9) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 2 3 1) (s 2 3 1)) (clash41 (h.1 2 4) p8)) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4))) (clash34 (h.2.1 1 4) p6))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p7 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.1 2 1) p10) (miss (a := x 2 2 2) (s 2 2 2)) (fun p11 =>
      step (h.1 3 2) (fun p12 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p12) (clash13 (h.2.2 3 1) p6) (clash03 (h.2.1 3 2) p9) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash02 (h.2.1 3 2) p9) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash02 (h.2.2 2 4) p2)) (clash32 (h.2.2 0 2) p9) (clash42 (h.2.2 0 3) p8) (miss (a := x 2 0 4) (s 2 0 4))) (clash43 (h.2.2 0 3) p8) (clash13 (h.2.2 0 4) p5)) (clash14 (h.2.2 0 4) p5)) (clash04 (h.2.1 1 4) p5)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash03 (h.2.1 1 4) p5))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 1 4) (clash14 (h.1 1 0) p5) (miss (a := x 1 1 4) (s 1 1 4)) (miss (a := x 1 2 4) (s 1 2 4)) (fun p6 =>
      step (h.2.1 2 1) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p2) (miss (a := x 2 3 1) (s 2 3 1)) (fun p7 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p2) (fun p8 =>
      step (h.1 3 3) (fun p9 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p9) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (miss (a := x 2 2 2) (s 2 2 2)) (clash32 (h.2.1 2 3) p10) (fun p12 =>
      step (h.1 2 1) (fun p13 =>
      step (h.1 1 1) (clash21 (h.2.2 1 0) p13) (clash01 (h.2.1 1 1) p5) (fun p14 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p14) (fun p15 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p9) (clash23 (h.2.2 4 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p15) (miss (a := x 3 4 4) (s 3 4 4))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 2 1 1) (s 2 1 1)) (clash01 (h.2.1 2 2) p11) (miss (a := x 2 1 3) (s 2 1 3)) (clash21 (h.2.1 2 4) p12))) (clash30 (h.2.1 2 3) p10) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 2 3 4) (s 2 3 4))) (clash43 (h.2.2 3 1) p8) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash24 (h.2.2 4 1) p7))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (fun p6 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p8 =>
      step (h.1 2 4) (fun p9 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p9) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p10 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (miss (a := x 2 2 2) (s 2 2 2)) (clash32 (h.2.1 2 3) p10) (fun p12 =>
      step (h.1 2 1) (clash41 (h.2.1 2 0) p9) (miss (a := x 2 1 1) (s 2 1 1)) (fun p13 =>
      step (h.1 1 1) (fun p14 =>
      step (h.1 3 2) (fun p15 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p15) (clash13 (h.2.2 3 1) p11) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash02 (h.2.1 3 2) p7) (miss (a := x 3 2 3) (s 3 2 3)) (clash23 (h.2.2 2 4) p12)) (clash31 (h.2.1 1 1) p11) (clash21 (h.2.2 1 2) p13) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash21 (h.2.1 2 4) p12))) (miss (a := x 1 3 2) (s 1 3 2)) (clash21 (h.2.2 3 3) p10) (clash03 (h.2.1 1 4) p5)) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.1 2 1) p8) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash32 (h.2.2 0 2) p7) (clash42 (h.2.2 0 3) p6) (miss (a := x 2 0 4) (s 2 0 4))) (clash43 (h.2.2 0 3) p6) (clash13 (h.2.2 0 4) p5)) (clash14 (h.2.2 0 4) p5)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash34 (h.2.1 1 3) p6) (fun p7 =>
      step (h.2.1 2 1) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p2) (miss (a := x 2 3 1) (s 2 3 1)) (fun p8 =>
      step (h.1 4 4) (fun p9 =>
      step (h.1 3 4) (clash43 (h.2.2 4 0) p9) (clash23 (h.2.2 4 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (fun p10 =>
      step (h.1 4 3) (clash43 (h.2.1 4 0) p9) (fun p11 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (fun p12 =>
      step (h.1 1 1) (fun p13 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p13) (miss (a := x 1 2 1) (s 1 2 1)) (fun p14 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (clash14 (h.2.2 2 2) p14) (fun p15 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (miss (a := x 2 2 2) (s 2 2 2)) (clash42 (h.2.2 2 3) p15) (fun p16 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p13) (miss (a := x 2 1 1) (s 2 1 1)) (fun p17 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 1 2) p17) (clash14 (h.2.2 2 2) p14) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 2 1 3) (s 2 1 3)) (clash21 (h.2.1 2 4) p16))) (miss (a := x 4 2 4) (s 4 2 4))) (clash32 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.1 1 1) p5) (fun p13 =>
      step (h.1 1 2) (fun p14 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 1 2) p13) (clash04 (h.2.2 1 3) p1) (fun p15 =>
      step (h.1 2 1) (fun p16 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p16) (miss (a := x 2 3 1) (s 2 3 1)) (fun p17 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (clash30 (h.2.1 2 2) p17) (fun p18 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 0 3) p18) (clash10 (h.2.1 4 4) p15)) (miss (a := x 2 0 4) (s 2 0 4))) (clash12 (h.2.2 3 3) p6) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p13) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p15))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p13) (clash32 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 3 1) p11) (clash23 (h.2.2 4 1) p8)) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash04 (h.2.2 3 4) p3)) (miss (a := x 3 4 4) (s 3 4 4))) (clash24 (h.2.2 4 1) p8) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))))) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p7 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (fun p8 =>
      step (h.2.1 3 3) (clash43 (h.2.2 0 3) p8) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 4 3) p6)) (clash14 (h.2.2 0 4) p5)) (miss (a := x 1 3 2) (s 1 3 2)) (clash43 (h.2.1 1 3) p6) (clash01 (h.2.2 3 4) p3)) (clash04 (h.2.1 1 4) p5))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 2 0) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 1 0) p5) (miss (a := x 2 2 0) (s 2 2 0)) (fun p6 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p6) (fun p7 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p6) (clash34 (h.2.1 3 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 4 2 0) (s 4 2 0))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.1 3 2) (clash13 (h.2.2 2 0) p9) (miss (a := x 3 2 1) (s 3 2 1)) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 3 2) p11) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (fun p13 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash01 (h.2.1 2 2) p13) (miss (a := x 2 1 3) (s 2 1 3)) (fun p14 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p7) (miss (a := x 3 1 2) (s 3 1 2)) (clash01 (h.2.1 3 3) p12) (clash23 (h.2.2 1 4) p14))) (clash32 (h.2.2 0 3) p12) (miss (a := x 2 0 4) (s 2 0 4))) (clash13 (h.2.2 0 4) p5)) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (clash12 (h.2.2 3 3) p8) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p6) (clash32 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash03 (h.2.1 1 4) p5)) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 3) p4) (clash04 (h.2.1 1 4) p5))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 2 0) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 1 0) p5) (miss (a := x 2 2 0) (s 2 2 0)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p9 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (miss (a := x 1 2 1) (s 1 2 1)) (fun p10 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p6) (fun p11 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p6) (clash43 (h.2.1 3 1) p11) (fun p12 =>
      step (h.1 2 3) (fun p13 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p13) (clash32 (h.2.2 4 1) p11) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p14 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (fun p15 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 1 2) p15) (clash14 (h.2.2 2 2) p10) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 2 1 3) (s 2 1 3)) (clash41 (h.2.1 2 4) p14))) (miss (a := x 2 3 1) (s 2 3 1)) (clash32 (h.2.2 3 2) p12) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p9) (miss (a := x 3 4 4) (s 3 4 4))) (clash42 (h.2.1 1 3) p9) (miss (a := x 1 2 4) (s 1 2 4))) (clash34 (h.2.1 1 4) p8))) (fun p7 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p7) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p8) (fun p9 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p10 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p13) (miss (a := x 2 3 1) (s 2 3 1)) (fun p14 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p6) (clash13 (h.2.2 3 1) p10) (clash23 (h.2.2 3 2) p14) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash24 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p9)) (miss (a := x 2 2 2) (s 2 2 2)) (clash12 (h.2.2 2 3) p8) (clash02 (h.2.2 2 4) p2))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash43 (h.2.1 1 4) p9))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 4 2 0) (s 4 2 0))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p6) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.2.1 3 4) (clash13 (h.2.2 0 4) p5) (clash23 (h.2.2 1 4) p10) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4)))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p7) (clash42 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.1 1 4) p5)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash03 (h.2.1 1 4) p5))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 4) (clash04 (h.1 1 0) p5) (miss (a := x 1 1 4) (s 1 1 4)) (miss (a := x 1 2 4) (s 1 2 4)) (fun p6 =>
      step (h.2.1 1 1) (clash01 (h.2.2 0 1) p0) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p7) (miss (a := x 3 1 2) (s 3 1 2)) (clash03 (h.2.2 1 3) p1) (fun p8 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (fun p9 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 3 2) p9) (fun p12 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p12) (clash04 (h.2.2 1 3) p1) (clash14 (h.2.2 2 3) p10) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash10 (h.2.1 3 4) p8)) (clash24 (h.2.1 1 3) p10) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash12 (h.2.1 3 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash41 (h.1 1 3) p6) (miss (a := x 1 4 1) (s 1 4 1))) (clash01 (h.2.2 4 4) p4)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.2.1 1 0) (clash40 (h.1 1 0) p5) (fun p6 =>
      step (h.2.1 1 1) (clash01 (h.2.2 0 1) p0) (clash01 (h.1 1 1) p6) (miss (a := x 1 2 1) (s 1 2 1)) (fun p7 =>
      step (h.1 3 3) (fun p8 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p8) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (fun p10 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p6) (miss (a := x 2 1 1) (s 2 1 1)) (clash01 (h.2.1 2 2) p10) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash23 (h.2.2 0 2) p10) (fun p14 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p15 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p8) (clash14 (h.2.1 3 1) p15) (miss (a := x 3 4 2) (s 3 4 2)) (clash04 (h.2.1 3 3) p14) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 1 2) (s 3 1 2)) (clash03 (h.2.2 1 3) p1) (clash23 (h.2.2 1 4) p11)) (clash13 (h.2.2 0 4) p5)) (clash24 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 2 2) (s 2 2 2)) (clash32 (h.2.1 2 3) p9) (clash12 (h.2.1 2 4) p11))) (clash30 (h.2.1 2 3) p9) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 2 3 4) (s 2 3 4))) (clash13 (h.2.2 3 1) p7) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 1 4 1) (s 1 4 1))) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 4 0) (s 1 4 0))))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 4) (clash04 (h.1 1 0) p5) (miss (a := x 1 1 4) (s 1 1 4)) (miss (a := x 1 2 4) (s 1 2 4)) (clash01 (h.2.2 3 4) p3) (fun p6 =>
      step (h.2.2 1 0) (clash30 (h.1 0 1) p1) (clash01 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p7) (fun p8 =>
      step (h.1 4 4) (fun p9 =>
      step (h.1 3 4) (clash43 (h.2.2 4 0) p9) (clash23 (h.2.2 4 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (fun p10 =>
      step (h.1 4 3) (clash43 (h.2.1 4 0) p9) (fun p11 =>
      step (h.2.2 2 1) (clash02 (h.2.1 0 1) p0) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 2 1) p8) (miss (a := x 3 2 1) (s 3 2 1)) (clash32 (h.2.1 4 1) p11)) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash04 (h.2.2 3 4) p3)) (miss (a := x 3 4 4) (s 3 4 4))) (clash24 (h.2.2 4 1) p8) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 4 1 0) (s 4 1 0)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p7) (miss (a := x 3 2 3) (s 3 2 3)) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p11 =>
      step (h.1 3 4) (fun p12 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p12) (clash13 (h.2.2 3 1) p8) (fun p13 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash30 (h.2.1 3 2) p13) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (fun p15 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p9) (miss (a := x 2 1 1) (s 2 1 1)) (clash01 (h.2.1 2 2) p15) (miss (a := x 2 1 3) (s 2 1 3)) (fun p16 =>
      step (h.2.1 4 4) (clash14 (h.2.2 0 4) p5) (clash24 (h.2.2 1 4) p16) (miss (a := x 4 2 4) (s 4 2 4)) (clash04 (h.2.2 3 4) p3) (miss (a := x 4 4 4) (s 4 4 4)))) (clash32 (h.2.2 0 3) p14) (miss (a := x 2 0 4) (s 2 0 4))) (clash13 (h.2.2 0 4) p5)) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash14 (h.2.1 3 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p6) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 1 2) (s 3 1 2)) (clash03 (h.2.2 1 3) p1) (clash21 (h.2.1 3 4) p10))) (clash31 (h.2.1 1 1) p8) (clash21 (h.2.1 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash43 (h.2.1 1 3) p6) (clash01 (h.2.2 3 4) p3)) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.1 1 4) p5))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p6 =>
      step (h.1 1 0) (fun p7 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash10 (h.2.1 1 1) p5) (fun p8 =>
      step (h.1 2 4) (fun p9 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p9) (miss (a := x 2 3 1) (s 2 3 1)) (fun p10 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p10) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (fun p12 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p7) (miss (a := x 1 2 1) (s 1 2 1)) (fun p13 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (clash14 (h.2.2 2 2) p13) (clash24 (h.2.2 2 3) p12) (miss (a := x 4 2 4) (s 4 2 4))) (clash21 (h.2.2 2 3) p12) (miss (a := x 1 2 4) (s 1 2 4))) (clash12 (h.2.1 2 4) p11))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.1 2 1) p8) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash30 (h.2.1 1 4) p6))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p10 =>
      step (h.1 1 0) (clash20 (h.2.1 1 0) p7) (clash21 (h.2.2 0 1) p10) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p11 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p13) (miss (a := x 2 3 1) (s 2 3 1)) (fun p14 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p15 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p16 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p13) (clash14 (h.2.1 3 1) p16) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p6) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 1 2) (s 3 1 2)) (clash01 (h.2.1 3 3) p15) (clash23 (h.2.2 1 4) p8)) (clash13 (h.2.2 0 4) p11)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (clash03 (h.2.1 1 4) p11))) (clash02 (h.2.2 0 2) p0) (clash20 (h.2.1 2 3) p9) (miss (a := x 2 0 4) (s 2 0 4))) (clash12 (h.2.1 2 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.2.1 1 0) p5) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 3 0 0) (s 3 0 0)) (fun p6 =>
      step (h.1 1 0) (clash10 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p7) (clash02 (h.2.2 0 2) p0) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (clash23 (h.2.2 0 3) p9) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (miss (a := x 3 1 2) (s 3 1 2)) (fun p11 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (fun p12 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p12) (fun p13 =>
      step (h.2.1 4 3) (clash03 (h.1 4 0) p6) (clash34 (h.2.2 1 3) p11) (clash14 (h.2.2 2 3) p13) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash02 (h.2.1 3 4) p10)) (clash01 (h.2.1 3 4) p10))) (miss (a := x 2 0 4) (s 2 0 4)))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p10 =>
      step (h.1 2 4) (fun p11 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p11) (miss (a := x 2 3 1) (s 2 3 1)) (fun p12 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p5) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p12) (miss (a := x 2 1 3) (s 2 1 3)) (fun p13 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (miss (a := x 3 1 2) (s 3 1 2)) (clash01 (h.2.1 3 3) p9) (clash23 (h.2.2 1 4) p13))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash02 (h.2.2 0 2) p0) (clash32 (h.2.2 0 3) p9) (miss (a := x 2 0 4) (s 2 0 4))) (clash13 (h.2.2 0 4) p7)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (clash03 (h.2.1 1 4) p7)))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p6 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash10 (h.2.1 1 1) p5) (fun p7 =>
      step (h.2.1 2 3) (clash13 (h.1 2 0) p7) (miss (a := x 2 1 3) (s 2 1 3)) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (fun p9 =>
      step (h.1 1 2) (fun p10 =>
      step (h.1 1 0) (clash20 (h.2.1 1 0) p10) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p13 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p5) (miss (a := x 3 1 2) (s 3 1 2)) (clash01 (h.2.1 3 3) p13) (fun p14 =>
      step (h.1 3 2) (clash13 (h.2.2 2 0) p10) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 2 2) p9) (miss (a := x 3 2 3) (s 3 2 3)) (clash12 (h.2.1 3 4) p14))) (clash13 (h.2.2 0 4) p11)) (clash01 (h.2.2 4 3) p2) (clash04 (h.2.1 1 4) p11))) (miss (a := x 1 2 1) (s 1 2 1)) (clash41 (h.2.2 2 2) p9) (clash32 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash24 (h.2.2 2 3) p8) (miss (a := x 4 2 4) (s 4 2 4))) (clash12 (h.2.2 3 3) p6) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 1 0) (clash20 (h.2.1 1 0) p9) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p10) (clash02 (h.2.2 0 2) p0) (clash20 (h.2.1 2 3) p8) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash40 (h.2.1 1 4) p6)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (clash21 (h.2.2 2 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash12 (h.2.1 2 4) p7)))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.2.1 1 0) p5) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 3 0 0) (s 3 0 0)) (fun p6 =>
      step (h.1 4 3) (clash03 (h.2.1 4 0) p6) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash41 (h.2.2 3 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (fun p8 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p9) (clash01 (h.2.2 4 3) p2) (fun p10 =>
      step (h.1 1 0) (clash10 (h.2.1 1 0) p5) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p11) (clash02 (h.2.2 0 2) p0) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (clash23 (h.2.2 0 3) p12) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p9) (miss (a := x 3 2 3) (s 3 2 3)) (clash02 (h.2.1 3 4) p13))) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash40 (h.2.1 1 4) p10))) (clash32 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 3 4) p1)) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash04 (h.2.2 3 4) p1))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p8 =>
      step (h.1 1 0) (fun p9 =>
      step (h.1 4 3) (fun p10 =>
      step (h.1 3 3) (clash43 (h.2.2 3 0) p10) (clash13 (h.2.2 3 1) p7) (fun p11 =>
      step (h.2.1 2 2) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 1 2) p5) (miss (a := x 2 2 2) (s 2 2 2)) (clash32 (h.2.2 3 2) p11) (miss (a := x 2 4 2) (s 2 4 2))) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash14 (h.2.2 3 1) p7) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash04 (h.2.2 3 4) p1)) (clash30 (h.2.1 1 1) p7) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash40 (h.2.1 1 4) p8))) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p6) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case150_partition : ∀ i j k, case150_red i j k + case150_blue i j k = 1 := by decide


def case150_twice (i j k : Fin 5) : ℕ :=
  (([1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case150_degree_two : Lines case150_twice 2 ∧ (∀ i j k, case150_twice i j k ≤ 2 * case150_blue i j k) ∧ (∀ i j k, case150_twice i j k = 2 ↔ i = 2 ∧ j = 2 ∧ k = 4) := by unfold Lines; decide

-- Class data row 160 (excluding the header)
def case160_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case160_regular_red : Lines case160_red 2 := by unfold Lines; decide

theorem case160_no_red : ¬ ContainsLatin case160_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (fun p3 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p4 =>
      step (h.1 1 3) (fun p5 =>
      step (h.1 0 3) (clash10 (h.2.2 3 0) p5) (fun p6 =>
      step (h.1 0 4) (fun p7 =>
      step (h.1 1 4) (clash34 (h.2.1 1 0) p5) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash42 (h.2.1 1 1) p8) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash02 (h.2.2 2 2) p1) (miss (a := x 2 2 3) (s 2 2 3)) (clash12 (h.2.2 2 4) p9))) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash34 (h.2.1 0 1) p6) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 1 3 1) (s 1 3 1)) (clash03 (h.2.1 1 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (miss (a := x 1 3 4) (s 1 3 4))) (clash01 (h.2.2 1 4) p2)) (clash01 (h.2.2 0 3) p0) (miss (a := x 1 0 4) (s 1 0 4)))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 3 2) (fun p3 =>
      step (h.1 3 1) (clash21 (h.2.1 3 0) p3) (fun p4 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash34 (h.2.2 1 1) p4) (clash04 (h.2.2 1 2) p1) (miss (a := x 4 1 3) (s 4 1 3)) (miss (a := x 4 1 4) (s 4 1 4))) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash03 (h.2.2 2 3) p2) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case160_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case160_regular_blue : Lines case160_blue 3 := by unfold Lines; decide

theorem case160_no_blue : ¬ ContainsLatin case160_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 1 0) p6) (fun p7 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p7) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash21 (h.2.2 3 3) p8) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p10 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p10) (fun p11 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (fun p12 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p13 =>
      step (h.1 3 3) (fun p14 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p14) (clash24 (h.2.1 3 1) p13) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (clash23 (h.2.1 3 1) p13) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash43 (h.2.2 2 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash14 (h.2.2 2 3) p11) (clash04 (h.2.2 2 4) p2)) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 3) p4) (clash34 (h.2.1 1 4) p9))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 4 2 0) (s 4 2 0))) (clash01 (h.2.2 1 1) p1) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (clash01 (h.2.2 4 3) p4) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 3) (fun p11 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p11) (fun p12 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p9) (clash42 (h.2.1 2 1) p12) (miss (a := x 2 2 2) (s 2 2 2)) (fun p13 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p14 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p6) (fun p15 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash10 (h.2.1 3 3) p15) (fun p16 =>
      step (h.1 3 3) (clash23 (h.2.2 3 0) p11) (fun p17 =>
      step (h.2.1 4 1) (clash14 (h.2.2 0 1) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash34 (h.2.2 3 1) p17) (clash24 (h.2.2 4 1) p12)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4)))) (clash23 (h.2.2 1 4) p10)) (clash20 (h.2.1 2 3) p13) (clash10 (h.2.1 2 4) p10)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (clash12 (h.2.2 3 3) p8) (miss (a := x 2 3 4) (s 2 3 4)))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (clash32 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash43 (h.2.1 1 4) p7))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p7) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p6) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p9 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash01 (h.2.1 2 2) p11) (miss (a := x 2 1 3) (s 2 1 3)) (fun p12 =>
      step (h.2.1 3 4) (clash13 (h.2.2 0 4) p5) (clash23 (h.2.2 1 4) p12) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4)))) (clash32 (h.2.2 0 3) p10) (clash12 (h.2.2 0 4) p5)) (clash13 (h.2.2 0 4) p5)) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p8) (clash03 (h.2.1 1 4) p5)) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 1 1) p1) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 3) p4) (clash04 (h.2.1 1 4) p5))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p7 =>
      step (h.2.1 4 4) (miss (a := x 4 0 4) (s 4 0 4)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (fun p9 =>
      step (h.1 1 1) (fun p10 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p10) (miss (a := x 1 2 1) (s 1 2 1)) (fun p11 =>
      step (h.1 2 3) (fun p12 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 1 0) p10) (clash32 (h.2.1 2 0) p12) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 4 2 0) (s 4 2 0))) (miss (a := x 2 3 1) (s 2 3 1)) (clash13 (h.2.1 2 2) p9) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash42 (h.2.1 1 3) p7) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.2 1 2) p9) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p8)) (clash04 (h.2.2 2 4) p2) (clash14 (h.2.2 3 4) p6) (miss (a := x 4 4 4) (s 4 4 4))) (clash34 (h.2.1 1 4) p6))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p7 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash01 (h.2.1 2 2) p9) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.2.1 3 4) (clash13 (h.2.2 0 4) p5) (clash23 (h.2.2 1 4) p10) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4)))) (clash32 (h.2.2 0 3) p8) (clash12 (h.2.2 0 4) p5)) (clash13 (h.2.2 0 4) p5)) (clash04 (h.2.1 1 4) p5)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash03 (h.2.1 1 4) p5))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 1 4) (clash14 (h.1 1 0) p5) (miss (a := x 1 1 4) (s 1 1 4)) (miss (a := x 1 2 4) (s 1 2 4)) (fun p6 =>
      step (h.2.2 1 1) (clash31 (h.1 0 1) p1) (clash01 (h.2.1 1 1) p5) (fun p7 =>
      step (h.1 2 4) (fun p8 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p8) (clash02 (h.2.2 2 1) p2) (miss (a := x 2 2 2) (s 2 2 2)) (fun p9 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p8) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (clash23 (h.2.1 2 3) p9) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 4) (s 2 2 4))) (clash14 (h.2.1 2 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 4 1 1) (s 4 1 1))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p6 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p7 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (fun p8 =>
      step (h.2.1 2 4) (clash12 (h.2.2 0 4) p5) (fun p9 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (fun p10 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (clash12 (h.2.1 3 2) p10) (miss (a := x 3 2 3) (s 3 2 3)) (fun p11 =>
      step (h.1 4 1) (fun p12 =>
      step (h.1 1 1) (clash41 (h.2.2 1 0) p12) (fun p13 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p13) (miss (a := x 1 3 2) (s 1 3 2)) (fun p14 =>
      step (h.2.2 4 3) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 1 3) p14) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 3 3) p6) (miss (a := x 4 4 3) (s 4 4 3))) (clash03 (h.2.1 1 4) p5)) (clash31 (h.2.2 1 2) p10) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 1 4) p9))) (clash03 (h.2.2 1 3) p1) (clash23 (h.2.2 1 4) p9)) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 2 3 4) (s 2 3 4)) (clash02 (h.2.2 4 4) p4)) (clash24 (h.2.2 0 2) p7) (clash34 (h.2.2 0 3) p6) (miss (a := x 4 0 4) (s 4 0 4))) (clash32 (h.2.2 0 3) p6) (clash12 (h.2.2 0 4) p5)) (clash13 (h.2.2 0 4) p5)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash34 (h.2.1 1 3) p6) (fun p7 =>
      step (h.2.2 1 1) (clash31 (h.1 0 1) p1) (clash01 (h.2.1 1 1) p5) (fun p8 =>
      step (h.1 2 4) (fun p9 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p9) (clash02 (h.2.2 2 1) p2) (miss (a := x 2 2 2) (s 2 2 2)) (fun p10 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p9) (miss (a := x 2 3 1) (s 2 3 1)) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash30 (h.2.1 2 2) p11) (clash20 (h.2.1 2 3) p10) (fun p12 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p13 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p13) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 2 3) p10) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash23 (h.2.2 0 4) p12))) (clash12 (h.2.2 3 3) p6) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 4) (s 2 2 4))) (clash14 (h.2.1 2 1) p8) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 4 1 1) (s 4 1 1)))) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p7 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p9 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (fun p10 =>
      step (h.1 4 3) (fun p11 =>
      step (h.1 4 4) (clash34 (h.2.1 4 0) p11) (clash04 (h.2.1 4 1) p10) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash14 (h.2.2 3 1) p7) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash04 (h.2.2 3 4) p3)) (clash24 (h.2.2 0 2) p9) (clash34 (h.2.2 0 3) p8) (miss (a := x 4 0 4) (s 4 0 4))) (clash32 (h.2.2 0 3) p8) (clash12 (h.2.2 0 4) p5)) (clash13 (h.2.2 0 4) p5)) (miss (a := x 1 3 2) (s 1 3 2)) (clash43 (h.2.1 1 3) p6) (clash01 (h.2.2 3 4) p3)) (clash04 (h.2.1 1 4) p5))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 2 0) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p6) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p7 =>
      step (h.2.1 1 3) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 1 3) (s 1 1 3)) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (fun p9 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p10 =>
      step (h.1 3 3) (fun p11 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p11) (clash24 (h.2.1 3 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (clash23 (h.2.1 3 1) p10) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash43 (h.2.2 2 2) p9) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash14 (h.2.2 2 3) p8) (clash04 (h.2.2 2 4) p2)) (clash21 (h.2.2 3 3) p7) (clash01 (h.2.2 4 3) p4)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 4 2 0) (s 4 2 0))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.1 3 3) (clash23 (h.2.2 3 0) p10) (fun p11 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash32 (h.2.1 3 1) p11) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 2 0) (s 4 2 0)) (clash24 (h.2.2 3 0) p10) (clash34 (h.2.2 4 0) p13)) (clash34 (h.2.1 3 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (clash12 (h.2.2 3 3) p8) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p6) (clash32 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash03 (h.2.1 1 4) p5)) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 3) p4) (clash04 (h.2.1 1 4) p5))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 2 0) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p6) (miss (a := x 2 3 1) (s 2 3 1)) (fun p7 =>
      step (h.2.1 2 3) (fun p8 =>
      step (h.1 3 0) (clash13 (h.2.2 0 0) p5) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p8) (fun p9 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 0 1) p0) (fun p10 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (clash02 (h.2.1 4 2) p10) (fun p11 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (miss (a := x 1 2 1) (s 1 2 1)) (fun p12 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p13 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p13) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (fun p14 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p15 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash12 (h.2.2 1 1) p13) (clash31 (h.2.1 2 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (fun p16 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash21 (h.2.1 4 3) p11) (clash24 (h.2.2 1 4) p16))) (clash34 (h.2.1 1 4) p14))) (clash21 (h.2.1 1 2) p12) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash41 (h.2.2 2 3) p11) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.2 2 4) p2)) (clash24 (h.2.2 0 3) p8) (miss (a := x 4 0 4) (s 4 0 4)))) (miss (a := x 2 1 3) (s 2 1 3)) (clash03 (h.1 2 2) p6) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 4 3) (s 2 4 3))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 4 2 0) (s 4 2 0))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p6) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.2.1 3 4) (clash13 (h.2.2 0 4) p5) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p11 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p9) (clash12 (h.2.1 2 1) p11) (miss (a := x 2 2 2) (s 2 2 2)) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p13 =>
      step (h.1 2 3) (fun p14 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p14) (clash14 (h.2.1 2 1) p11) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p15 =>
      step (h.1 3 3) (clash23 (h.2.2 3 0) p14) (clash13 (h.2.2 3 1) p6) (fun p16 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p17 =>
      step (h.1 3 4) (fun p18 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 2 0) (s 4 2 0)) (clash24 (h.2.2 3 0) p14) (clash34 (h.2.2 4 0) p18)) (clash24 (h.2.1 3 1) p17) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p8) (miss (a := x 3 4 4) (s 3 4 4))) (clash32 (h.2.1 3 2) p16) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4)))) (miss (a := x 2 3 1) (s 2 3 1)) (clash03 (h.2.1 2 2) p13) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash20 (h.2.1 2 3) p12) (clash12 (h.2.2 0 4) p5)) (miss (a := x 2 2 4) (s 2 2 4))) (clash12 (h.2.2 1 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (clash32 (h.2.2 1 4) p10)) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p7) (clash42 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.1 1 4) p5)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p3) (clash03 (h.2.1 1 4) p5))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 4) (clash04 (h.1 1 0) p5) (miss (a := x 1 1 4) (s 1 1 4)) (miss (a := x 1 2 4) (s 1 2 4)) (fun p6 =>
      step (h.2.1 1 1) (clash01 (h.2.2 0 1) p0) (fun p7 =>
      step (h.2.2 1 0) (clash30 (h.1 0 1) p1) (clash01 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p8 =>
      step (h.1 4 3) (clash13 (h.2.1 4 0) p8) (fun p9 =>
      step (h.1 3 3) (fun p10 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p10) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p11 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 4 4) (clash14 (h.2.1 4 0) p8) (clash34 (h.2.1 4 1) p9) (fun p14 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash41 (h.2.2 4 2) p14) (fun p15 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (fun p16 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash23 (h.2.2 2 1) p12) (clash13 (h.2.2 2 2) p16) (miss (a := x 3 2 3) (s 3 2 3)) (fun p17 =>
      step (h.2.1 4 4) (miss (a := x 4 0 4) (s 4 0 4)) (clash04 (h.1 4 1) p8) (clash34 (h.2.2 2 4) p17) (clash14 (h.2.2 3 4) p6) (miss (a := x 4 4 4) (s 4 4 4)))) (clash42 (h.2.1 1 3) p15) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash24 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 2 2) (s 2 2 2)) (clash32 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (clash43 (h.2.2 3 1) p9) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash14 (h.2.2 3 4) p6))) (miss (a := x 1 2 1) (s 1 2 1)) (clash41 (h.1 1 3) p6) (miss (a := x 1 4 1) (s 1 4 1))) (clash01 (h.2.2 4 4) p4)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.2.1 1 0) (clash40 (h.1 1 0) p5) (fun p6 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p6) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p7 =>
      step (h.2.1 2 4) (clash12 (h.2.2 0 4) p5) (clash42 (h.2.2 1 4) p7) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 2 3 4) (s 2 3 4)) (clash02 (h.2.2 4 4) p4))) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 4 0) (s 1 4 0))))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 4) (clash04 (h.1 1 0) p5) (miss (a := x 1 1 4) (s 1 1 4)) (miss (a := x 1 2 4) (s 1 2 4)) (clash01 (h.2.2 3 4) p3) (fun p6 =>
      step (h.2.2 1 0) (clash30 (h.1 0 1) p1) (clash01 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p7 =>
      step (h.1 4 3) (clash13 (h.2.1 4 0) p7) (fun p8 =>
      step (h.1 4 4) (clash14 (h.2.1 4 0) p7) (clash34 (h.2.1 4 1) p8) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash04 (h.2.2 3 4) p3)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p9) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p12 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (clash12 (h.2.1 2 1) p12) (miss (a := x 2 2 2) (s 2 2 2)) (fun p13 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 2 2) p7) (clash24 (h.2.2 2 3) p13) (clash12 (h.2.1 4 4) p10)) (miss (a := x 2 2 4) (s 2 2 4))) (clash32 (h.2.2 1 2) p11) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p10)) (clash03 (h.2.2 1 3) p1) (clash43 (h.2.2 1 4) p10))) (clash31 (h.2.1 1 1) p8) (clash21 (h.2.1 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (clash43 (h.2.1 1 3) p6) (clash01 (h.2.2 3 4) p3)) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.1 1 4) p5))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p6 =>
      step (h.1 1 0) (fun p7 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 1 1) p5) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 3 1) (s 2 3 1)) (fun p8 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 1 1) (s 3 1 1)) (clash03 (h.2.2 2 1) p4) (fun p9 =>
      step (h.1 4 3) (fun p10 =>
      step (h.1 2 3) (clash42 (h.2.2 3 0) p10) (miss (a := x 2 3 1) (s 2 3 1)) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash12 (h.2.2 1 1) p5) (clash31 (h.2.1 2 2) p11) (miss (a := x 2 1 3) (s 2 1 3)) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p13 =>
      step (h.1 2 2) (fun p14 =>
      step (h.1 3 0) (clash13 (h.2.2 0 0) p7) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p13) (fun p15 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p4) (fun p16 =>
      step (h.2.2 1 2) (miss (a := x 0 1 2) (s 0 1 2)) (clash12 (h.1 1 1) p5) (clash31 (h.2.1 2 2) p11) (clash21 (h.2.1 3 2) p16) (miss (a := x 4 1 2) (s 4 1 2))) (miss (a := x 3 2 3) (s 3 2 3)) (clash02 (h.2.1 3 4) p15))) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (clash02 (h.2.1 2 3) p13) (miss (a := x 2 2 4) (s 2 2 4))) (clash10 (h.2.1 2 4) p12))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash34 (h.2.2 3 1) p9) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash14 (h.2.2 3 4) p6)) (clash23 (h.2.2 4 1) p8))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash30 (h.2.1 1 4) p6))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p7) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 2 2) (s 2 2 2)) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash20 (h.2.1 2 3) p8) (fun p9 =>
      step (h.1 1 0) (clash20 (h.2.1 1 0) p7) (fun p10 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p10) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p13) (miss (a := x 2 3 1) (s 2 3 1)) (fun p14 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p13) (fun p15 =>
      step (h.1 3 3) (fun p16 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 2 0) (s 4 2 0)) (clash34 (h.2.2 3 0) p16) (clash24 (h.2.2 4 0) p13)) (clash43 (h.2.1 3 1) p15) (clash23 (h.2.2 3 2) p14) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p6) (miss (a := x 3 4 4) (s 3 4 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash14 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash12 (h.2.2 1 2) p5) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p9))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash21 (h.2.2 0 4) p9))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.2.1 1 0) p5) (miss (a := x 2 0 0) (s 2 0 0)) (fun p6 =>
      step (h.1 1 0) (clash10 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash14 (h.2.2 0 1) p7) (clash04 (h.2.2 0 2) p0) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash42 (h.2.2 0 3) p9) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (fun p11 =>
      step (h.1 2 3) (fun p12 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p12) (fun p13 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (clash42 (h.2.1 2 1) p13) (miss (a := x 2 2 2) (s 2 2 2)) (fun p14 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p15 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p15) (fun p16 =>
      step (h.1 3 4) (clash04 (h.2.1 3 0) p6) (clash23 (h.2.2 4 1) p13) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p16) (miss (a := x 3 4 4) (s 3 4 4))) (clash01 (h.2.2 4 4) p2)) (clash21 (h.2.2 2 3) p14) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 2 3 1) (s 2 3 1)) (clash13 (h.2.1 2 2) p11) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p10))) (miss (a := x 4 0 4) (s 4 0 4)))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p9 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (fun p10 =>
      step (h.1 2 4) (fun p11 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p11) (miss (a := x 2 3 1) (s 2 3 1)) (fun p12 =>
      step (h.1 3 3) (clash03 (h.2.1 3 0) p6) (clash13 (h.2.2 3 1) p8) (clash23 (h.2.2 3 2) p12) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash24 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 2 2 2) (s 2 2 2)) (clash02 (h.2.1 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash12 (h.2.2 0 4) p7)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 3 3) p1) (clash03 (h.2.1 1 4) p7))) (miss (a := x 4 0 0) (s 4 0 0))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (fun p6 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 1 1) p5) (clash02 (h.2.2 2 1) p4) (miss (a := x 2 3 1) (s 2 3 1)) (fun p7 =>
      step (h.1 3 4) (fun p8 =>
      step (h.1 4 4) (clash34 (h.2.2 4 0) p8) (clash24 (h.2.2 4 1) p7) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash41 (h.2.2 4 2) p9) (clash01 (h.2.2 4 3) p2) (fun p10 =>
      step (h.1 1 0) (fun p11 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p11) (miss (a := x 1 2 1) (s 1 2 1)) (fun p12 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p4) (clash13 (h.2.2 2 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (fun p13 =>
      step (h.1 3 0) (clash40 (h.2.1 3 0) p8) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash32 (h.2.2 0 3) p14) (fun p15 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash12 (h.2.2 1 1) p5) (fun p16 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash23 (h.2.2 1 2) p16) (clash01 (h.2.1 3 3) p14) (clash21 (h.2.1 3 4) p13)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p15))) (clash20 (h.2.1 3 4) p13))) (clash32 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash40 (h.2.1 1 4) p10))) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash23 (h.2.2 4 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4)))) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.2.1 2 2) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 1 2) p5) (miss (a := x 2 2 2) (s 2 2 2)) (fun p7 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 1 2) p5) (fun p8 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 1 2) (s 4 1 2)) (clash34 (h.2.2 2 2) p8) (miss (a := x 4 3 2) (s 4 3 2)) (fun p9 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 2 0) (s 4 2 0)) (fun p10 =>
      step (h.1 3 3) (clash43 (h.2.2 3 0) p10) (fun p11 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash31 (h.2.2 3 1) p11) (miss (a := x 1 3 2) (s 1 3 2)) (fun p12 =>
      step (h.1 1 2) (fun p13 =>
      step (h.1 1 0) (clash20 (h.2.1 1 0) p13) (fun p14 =>
      step (h.2.1 4 1) (clash14 (h.2.2 0 1) p14) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash01 (h.1 4 3) p10) (clash21 (h.1 4 4) p9)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash40 (h.2.1 1 4) p6)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (clash32 (h.2.1 1 3) p12) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 3 4) p1)) (clash23 (h.2.2 3 2) p7) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash20 (h.1 4 4) p9))) (clash23 (h.2.2 3 2) p7) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 2 4 2) (s 2 4 2)))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.2.1 1 0) p5) (miss (a := x 2 0 0) (s 2 0 0)) (fun p6 =>
      step (h.1 3 4) (clash04 (h.2.1 3 0) p6) (fun p7 =>
      step (h.1 3 3) (clash03 (h.2.1 3 0) p6) (clash43 (h.2.1 3 1) p7) (fun p8 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash42 (h.2.1 3 1) p7) (clash32 (h.2.1 3 2) p8) (miss (a := x 3 2 3) (s 3 2 3)) (fun p9 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash31 (h.2.1 3 2) p8) (fun p10 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash34 (h.2.2 1 3) p10) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (fun p12 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 1 1) p3) (fun p13 =>
      step (h.1 1 0) (clash10 (h.2.1 1 0) p5) (fun p14 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash03 (h.2.1 1 1) p14) (miss (a := x 1 3 2) (s 1 3 2)) (fun p15 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p16 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p16) (clash01 (h.2.2 4 3) p2) (fun p17 =>
      step (h.1 2 3) (fun p18 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p18) (clash32 (h.2.2 4 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p17)) (miss (a := x 2 3 1) (s 2 3 1)) (clash32 (h.2.2 3 2) p8) (clash12 (h.2.2 3 3) p15) (miss (a := x 2 3 4) (s 2 3 4)))) (clash32 (h.2.1 1 3) p15) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p14 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p15 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p15) (fun p16 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p17 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p18 =>
      step (h.2.1 4 3) (clash24 (h.2.2 0 3) p18) (clash34 (h.2.2 1 3) p10) (clash14 (h.2.2 2 3) p16) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash12 (h.2.2 0 4) p14)) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p16) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 3) p2) (clash04 (h.2.1 1 4) p14))) (miss (a := x 2 3 1) (s 2 3 1)) (clash32 (h.2.2 4 1) p7)) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p11))) (clash21 (h.2.1 3 4) p9))) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 4 0 0) (s 4 0 0))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p8 =>
      step (h.1 1 0) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (clash12 (h.2.2 1 2) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p11 =>
      step (h.2.2 3 3) (clash43 (h.1 0 3) p1) (clash23 (h.2.1 1 3) p6) (clash03 (h.2.1 2 3) p11) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 4 3 3) (s 4 3 3))) (clash10 (h.2.1 2 4) p10))) (clash30 (h.2.1 1 1) p7) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash40 (h.2.1 1 4) p8))) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p6) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case160_partition : ∀ i j k, case160_red i j k + case160_blue i j k = 1 := by decide


def case160_twice (i j k : Fin 5) : ℕ :=
  (([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case160_degree_two : Lines case160_twice 2 ∧ (∀ i j k, case160_twice i j k ≤ 2 * case160_blue i j k) ∧ (∀ i j k, case160_twice i j k = 2 ↔ i = 2 ∧ j = 3 ∧ k = 0) := by unfold Lines; decide

-- Class data row 192 (excluding the header)
def case192_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case192_regular_red : Lines case192_red 2 := by unfold Lines; decide

theorem case192_no_red : ¬ ContainsLatin case192_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (clash01 (h.2.2 0 3) p0) (fun p3 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (miss (a := x 1 1 1) (s 1 1 1)) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash13 (h.2.1 1 2) p4) (fun p5 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (miss (a := x 3 3 1) (s 3 3 1)) (fun p6 =>
      step (h.1 3 4) (miss (a := x 3 4 0) (s 3 4 0)) (miss (a := x 3 4 1) (s 3 4 1)) (clash34 (h.2.1 3 2) p6) (miss (a := x 3 4 3) (s 3 4 3)) (fun p7 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 1 4) (clash24 (h.2.1 1 0) p9) (fun p10 =>
      step (h.1 0 4) (fun p11 =>
      step (h.1 0 3) (clash43 (h.2.1 0 0) p11) (fun p12 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p9) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 2 2 2) (s 2 2 2)) (miss (a := x 2 2 3) (s 2 2 3)) (fun p13 =>
      step (h.1 2 3) (fun p14 =>
      step (h.1 3 0) (fun p15 =>
      step (h.1 3 1) (clash01 (h.2.1 3 0) p15) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 3 1 2) (s 3 1 2)) (fun p16 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p17 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (clash24 (h.2.2 1 1) p17) (miss (a := x 4 2 1) (s 4 2 1)) (clash04 (h.2.2 3 1) p12) (miss (a := x 4 4 1) (s 4 4 1))) (miss (a := x 2 1 2) (s 2 1 2)) (clash32 (h.2.2 1 3) p16) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 3 1 4) (s 3 1 4))) (clash20 (h.2.1 3 1) p8) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 0 4) (s 3 0 4))) (miss (a := x 2 3 1) (s 2 3 1)) (miss (a := x 2 3 2) (s 2 3 2)) (miss (a := x 2 3 3) (s 2 3 3)) (clash23 (h.2.1 2 4) p13))) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (clash10 (h.2.2 4 1) p10) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash31 (h.2.2 2 1) p8) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 3 2 2) (s 3 2 2)) (miss (a := x 3 2 3) (s 3 2 3)) (clash42 (h.2.1 3 4) p7))) (clash13 (h.2.2 3 3) p5) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 1 3) (s 1 1 3)) (clash01 (h.2.2 1 4) p2)))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p3 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.2 1 2) p1) (miss (a := x 1 1 3) (s 1 1 3)) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p5 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (miss (a := x 3 3 1) (s 3 3 1)) (clash13 (h.2.2 3 2) p5) (fun p6 =>
      step (h.1 3 1) (fun p7 =>
      step (h.1 3 0) (clash10 (h.2.1 3 0) p7) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash32 (h.2.2 0 1) p8) (fun p9 =>
      step (h.1 2 4) (miss (a := x 2 4 0) (s 2 4 0)) (miss (a := x 2 4 1) (s 2 4 1)) (clash04 (h.2.1 2 2) p9) (fun p10 =>
      step (h.2.1 4 3) (miss (a := x 4 0 3) (s 4 0 3)) (miss (a := x 4 1 3) (s 4 1 3)) (clash04 (h.2.2 2 3) p2) (miss (a := x 4 3 3) (s 4 3 3)) (clash24 (h.2.2 4 3) p10)) (miss (a := x 2 4 4) (s 2 4 4))) (miss (a := x 2 0 3) (s 2 0 3)) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 0 4) (s 3 0 4))) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 3 1 2) (s 3 1 2)) (clash31 (h.2.1 3 3) p6) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 3 3 4) (s 3 3 4))) (clash03 (h.2.1 1 3) p3) (miss (a := x 1 3 4) (s 1 3 4)))) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case192_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case192_regular_blue : Lines case192_blue 3 := by unfold Lines; decide

theorem case192_no_blue : ¬ ContainsLatin case192_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash12 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p6 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash01 (h.2.1 3 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (fun p7 =>
      step (h.2.1 3 3) (clash23 (h.1 3 0) p6) (miss (a := x 3 1 3) (s 3 1 3)) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p9) (clash01 (h.2.2 4 3) p4) (fun p10 =>
      step (h.2.2 3 4) (clash23 (h.2.1 0 4) p2) (clash43 (h.2.1 1 4) p10) (miss (a := x 2 3 4) (s 2 3 4)) (clash13 (h.2.1 3 4) p7) (miss (a := x 4 3 4) (s 4 3 4)))) (clash31 (h.2.2 2 3) p8) (clash01 (h.2.2 2 4) p2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 4 3) p4))) (miss (a := x 4 0 2) (s 4 0 2))) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p7) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (clash02 (h.2.2 3 2) p3) (fun p10 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash30 (h.2.1 2 3) p10) (fun p11 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p7) (miss (a := x 2 1 1) (s 2 1 1)) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 0 2) p5) (fun p15 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash23 (h.2.2 1 2) p12) (miss (a := x 3 1 3) (s 3 1 3)) (fun p16 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p11) (clash34 (h.2.2 1 4) p16) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash23 (h.2.2 0 4) p11)) (clash24 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p8)) (clash12 (h.2.1 2 2) p12) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p11))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash01 (h.2.2 1 1) p1) (miss (a := x 1 1 2) (s 1 1 2)) (clash21 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 1 2) (clash12 (h.1 1 0) p5) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash12 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash01 (h.2.1 3 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (fun p8 =>
      step (h.2.1 4 4) (fun p9 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p11 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash23 (h.2.1 2 1) p11) (fun p12 =>
      step (h.1 2 1) (fun p13 =>
      step (h.1 1 1) (clash21 (h.2.2 1 0) p13) (clash01 (h.2.2 1 1) p1) (miss (a := x 1 1 2) (s 1 1 2)) (fun p14 =>
      step (h.2.1 4 3) (clash43 (h.1 4 0) p9) (clash14 (h.2.2 1 3) p14) (miss (a := x 4 2 3) (s 4 2 3)) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p12) (miss (a := x 2 1 3) (s 2 1 3)) (clash32 (h.2.2 1 4) p8)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 2) p6) (clash02 (h.2.1 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.2 0 4) p9)) (clash34 (h.2.2 1 4) p8) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 4 0 2) (s 4 0 2))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 4 2) p4)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p6) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p7) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (fun p10 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p7) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p10) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 0 2) p5) (clash23 (h.2.2 0 3) p12) (fun p15 =>
      step (h.2.1 4 4) (clash34 (h.2.2 0 4) p15) (clash24 (h.2.2 1 4) p11) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash24 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p8)) (clash32 (h.2.1 2 2) p10) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (clash10 (h.2.1 2 4) p11))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash01 (h.2.2 1 1) p1) (miss (a := x 1 1 2) (s 1 1 2)) (clash21 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p7 =>
      step (h.2.1 2 0) (clash02 (h.2.2 0 0) p0) (clash12 (h.2.2 1 0) p6) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 3 0) (s 2 3 0)) (fun p8 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p2) (fun p9 =>
      step (h.1 3 3) (fun p10 =>
      step (h.1 4 3) (clash34 (h.2.2 3 0) p10) (miss (a := x 4 3 1) (s 4 3 1)) (clash04 (h.2.2 3 2) p3) (fun p11 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash14 (h.2.2 0 1) p5) (miss (a := x 4 0 2) (s 4 0 2)) (clash30 (h.2.1 4 3) p11) (fun p12 =>
      step (h.2.2 2 4) (clash14 (h.1 0 2) p2) (clash32 (h.2.1 1 4) p7) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 3 2 4) (s 3 2 4)) (clash02 (h.2.1 4 4) p12))) (miss (a := x 4 3 4) (s 4 3 4))) (clash23 (h.2.2 3 1) p9) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p7)) (clash01 (h.1 2 4) p8)))) (clash01 (h.2.1 1 1) p5) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 4 2) (fun p8 =>
      step (h.1 4 3) (clash23 (h.2.1 4 0) p8) (miss (a := x 4 3 1) (s 4 3 1)) (clash04 (h.2.2 3 2) p3) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p10 =>
      step (h.1 1 3) (fun p11 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p11) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.2.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 1 0) (s 3 1 0)) (clash43 (h.2.2 2 0) p8) (clash13 (h.2.2 3 0) p11) (clash23 (h.2.2 4 0) p13)) (clash34 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash21 (h.2.2 3 1) p10) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p7)) (clash02 (h.2.2 3 2) p3) (clash42 (h.2.2 3 3) p9) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 4 3 4) (s 4 3 4))) (clash04 (h.2.2 2 1) p2) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (clash14 (h.2.2 2 4) p7))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.1 1 1) p5) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash21 (h.1 1 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p6 =>
      step (h.1 4 4) (fun p7 =>
      step (h.1 4 2) (clash42 (h.2.1 4 0) p7) (clash04 (h.2.2 2 1) p2) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p9) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (fun p11 =>
      step (h.1 2 4) (clash42 (h.2.2 4 0) p7) (fun p12 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p12) (clash23 (h.2.1 2 2) p11) (fun p13 =>
      step (h.2.1 4 3) (clash13 (h.1 4 0) p6) (clash04 (h.2.2 1 3) p1) (miss (a := x 4 2 3) (s 4 2 3)) (clash24 (h.2.2 3 3) p13) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p10)) (clash12 (h.2.2 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4)))) (clash41 (h.2.2 2 4) p8))) (clash04 (h.2.1 4 1) p6) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 3 0) (s 2 3 0)) (fun p6 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p6) (clash34 (h.2.2 4 1) p7) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash41 (h.2.2 4 2) p8) (clash01 (h.2.2 4 3) p4) (fun p9 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p10 =>
      step (h.2.2 1 1) (clash01 (h.2.1 0 1) p0) (clash31 (h.2.1 1 1) p10) (miss (a := x 2 1 1) (s 2 1 1)) (clash41 (h.2.1 3 1) p7) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p9))) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4)))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p9) (miss (a := x 4 3 1) (s 4 3 1)) (clash04 (h.2.2 3 2) p3) (fun p10 =>
      step (h.2.2 1 3) (clash03 (h.1 0 1) p1) (clash21 (h.2.1 1 3) p6) (miss (a := x 2 1 3) (s 2 1 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash31 (h.2.1 4 3) p10)) (miss (a := x 4 3 4) (s 4 3 4))) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (miss (a := x 1 1 2) (s 1 1 2)) (clash21 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 2) (clash02 (h.1 1 0) p5) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.2.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 3 0) (s 2 3 0)) (fun p7 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p7) (fun p8 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p7) (clash43 (h.2.2 4 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash31 (h.2.2 4 3) p9) (fun p10 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p11 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p11) (miss (a := x 1 1 2) (s 1 1 2)) (fun p12 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p11) (fun p13 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p13) (miss (a := x 2 1 3) (s 2 1 3)) (fun p14 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p15 =>
      step (h.2.1 4 3) (clash24 (h.2.2 0 3) p15) (clash14 (h.2.2 1 3) p12) (miss (a := x 4 2 3) (s 4 2 3)) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 4 3) (s 4 4 3))) (clash10 (h.2.1 2 4) p14))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p10))) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 4 2) p4)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p6) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p9) (miss (a := x 4 3 1) (s 4 3 1)) (fun p10 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.1 2 1) p11) (fun p12 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p12) (miss (a := x 2 1 3) (s 2 1 3)) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.2.2 0 0) (clash10 (h.1 0 0) p0) (clash20 (h.1 1 0) p5) (clash40 (h.2.1 2 0) p14) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (clash34 (h.2.1 2 1) p11) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p8))) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.2 3 2) p10) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (miss (a := x 1 1 2) (s 1 1 2)) (clash21 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash13 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p7 =>
      step (h.2.2 0 2) (clash12 (h.1 0 0) p0) (clash02 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p8 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p6) (clash01 (h.2.1 3 2) p8) (miss (a := x 3 1 3) (s 3 1 3)) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash02 (h.2.1 3 2) p8) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p11) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p13 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash23 (h.2.1 2 1) p13) (clash02 (h.2.2 3 2) p3) (fun p14 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash30 (h.2.1 2 3) p14) (fun p15 =>
      step (h.1 2 4) (fun p16 =>
      step (h.2.2 1 0) (clash30 (h.1 0 1) p1) (clash01 (h.2.1 1 0) p5) (clash41 (h.2.1 2 0) p16) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 4 1 0) (s 4 1 0))) (clash24 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4))) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 2) p11) (clash32 (h.2.2 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (clash01 (h.2.2 4 4) p4)) (clash31 (h.2.2 2 3) p10) (clash32 (h.2.1 1 4) p7)) (miss (a := x 3 2 4) (s 3 2 4)))) (miss (a := x 4 0 2) (s 4 0 2)))) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (fun p8 =>
      step (h.2.2 0 0) (clash10 (h.1 0 0) p0) (clash20 (h.1 1 0) p5) (fun p9 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p9) (fun p10 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p10) (clash02 (h.2.2 3 2) p3) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.2 2 1) p8) (fun p12 =>
      step (h.1 2 1) (clash01 (h.2.1 2 0) p9) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p12) (miss (a := x 2 1 3) (s 2 1 3)) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p12) (fun p14 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 0 2) p5) (clash20 (h.2.1 3 3) p14) (fun p15 =>
      step (h.2.1 4 4) (clash34 (h.2.2 0 4) p15) (clash24 (h.2.2 1 4) p13) (clash14 (h.2.2 2 4) p7) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 3 2 4) (s 3 2 4)))) (clash32 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (clash14 (h.2.2 2 4) p7))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash13 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.2.2 0 0) (clash10 (h.1 0 0) p0) (clash20 (h.1 1 0) p5) (fun p6 =>
      step (h.2.2 1 0) (clash30 (h.1 0 1) p1) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p7) (fun p8 =>
      step (h.1 3 3) (fun p9 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p2) (clash34 (h.2.2 3 0) p9) (fun p10 =>
      step (h.2.1 4 1) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 1 1) (s 4 1 1)) (fun p11 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 1 1) (s 2 1 1)) (clash42 (h.2.2 2 1) p11) (clash12 (h.2.2 3 1) p8) (fun p12 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p9) (clash23 (h.2.2 4 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash31 (h.2.2 4 3) p13) (fun p14 =>
      step (h.2.2 2 4) (clash04 (h.1 0 2) p2) (clash42 (h.2.1 1 4) p14) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 3 2 4) (s 3 2 4)) (clash14 (h.1 4 2) p11))) (miss (a := x 3 4 4) (s 3 4 4)))) (miss (a := x 4 3 1) (s 4 3 1)) (clash01 (h.1 4 4) p10))) (clash13 (h.2.2 3 1) p8) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p3)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.1 2 0) p6) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 4 1 0) (s 4 1 0))) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 3 0) (s 2 3 0)) (fun p6 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p4) (fun p7 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash21 (h.2.2 3 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p8 =>
      step (h.1 3 3) (fun p9 =>
      step (h.1 4 3) (clash34 (h.2.2 3 0) p9) (miss (a := x 4 3 1) (s 4 3 1)) (fun p10 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p6) (fun p11 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash01 (h.1 1 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 3 0 1) (s 3 0 1)) (clash40 (h.2.1 4 1) p11)) (clash34 (h.2.1 4 2) p10) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (clash23 (h.2.2 3 1) p7) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p8))) (clash01 (h.1 2 4) p6))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (clash01 (h.2.1 1 1) p5) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p7) (clash12 (h.2.1 1 3) p6) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 4 2) (fun p10 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p9) (miss (a := x 4 3 1) (s 4 3 1)) (fun p11 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.2.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 1 0) (s 3 1 0)) (clash43 (h.2.2 2 0) p10) (clash13 (h.2.2 3 0) p9) (clash23 (h.2.2 4 0) p13)) (clash34 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash42 (h.2.2 3 2) p11) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (clash14 (h.2.2 2 4) p8)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p8))) (clash14 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash01 (h.2.2 1 1) p3) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p7) (clash12 (h.2.1 1 3) p6) (fun p8 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (fun p10 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p4) (fun p11 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash01 (h.1 1 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 4 1) p11)) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (clash14 (h.2.2 2 4) p8)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p8))) (clash14 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.1 1 0) p5) (fun p6 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p6) (fun p7 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p7) (fun p8 =>
      step (h.1 2 1) (clash01 (h.2.1 2 0) p6) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p8) (miss (a := x 2 1 3) (s 2 1 3)) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.1 2 1) p7) (clash32 (h.2.1 2 2) p8) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (fun p11 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (clash12 (h.2.1 3 2) p11) (clash23 (h.2.2 2 3) p10) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p9)) (miss (a := x 2 2 4) (s 2 2 4)))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (clash31 (h.2.1 1 1) p6) (miss (a := x 1 1 2) (s 1 1 2)) (fun p7 =>
      step (h.1 3 3) (fun p8 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p8) (fun p9 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p4) (clash12 (h.2.2 3 1) p6) (clash32 (h.2.2 4 1) p9)) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 3 1) p6) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (clash01 (h.2.1 1 1) p5) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.1 1 3) (fun p7 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p7) (fun p8 =>
      step (h.2.2 1 1) (clash01 (h.1 0 1) p3) (clash01 (h.2.1 1 1) p5) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 3 1) p8) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash01 (h.2.2 1 1) p3) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 3 3) (fun p8 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p8) (fun p9 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p10 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p4) (clash24 (h.2.2 2 1) p10) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (fun p11 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p12) (clash01 (h.2.2 4 3) p2) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p4) (clash34 (h.2.2 3 0) p8) (clash24 (h.2.2 4 0) p14)) (clash32 (h.2.2 4 1) p9) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p13))) (clash12 (h.2.1 1 3) p6) (clash41 (h.2.2 2 4) p11))) (clash12 (h.2.2 3 1) p7) (clash32 (h.2.2 4 1) p9)) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 3 1) p7) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (clash01 (h.2.2 1 1) p3) (miss (a := x 1 1 2) (s 1 1 2)) (fun p7 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (fun p8 =>
      step (h.1 3 4) (fun p9 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p4) (clash14 (h.2.2 3 0) p6) (clash34 (h.2.2 4 0) p9)) (clash34 (h.2.1 3 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (miss (a := x 1 1 4) (s 1 1 4))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case192_partition : ∀ i j k, case192_red i j k + case192_blue i j k = 1 := by decide


def case192_twice (i j k : Fin 5) : ℕ :=
  (([0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case192_degree_two : Lines case192_twice 2 ∧ (∀ i j k, case192_twice i j k ≤ 2 * case192_blue i j k) ∧ (∀ i j k, case192_twice i j k = 2 ↔ i = 3 ∧ j = 2 ∧ k = 3) := by unfold Lines; decide

-- Class data row 214 (excluding the header)
def case214_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case214_regular_red : Lines case214_red 2 := by unfold Lines; decide

theorem case214_no_red : ¬ ContainsLatin case214_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p3 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (clash30 (h.2.1 1 2) p4) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p6 =>
      step (h.1 2 4) (miss (a := x 2 4 0) (s 2 4 0)) (miss (a := x 2 4 1) (s 2 4 1)) (clash04 (h.2.1 2 2) p6) (fun p7 =>
      step (h.1 3 1) (fun p8 =>
      step (h.1 2 1) (clash32 (h.2.2 1 0) p8) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.1 2 1) p9) (miss (a := x 2 2 2) (s 2 2 2)) (miss (a := x 2 2 3) (s 2 2 3)) (fun p10 =>
      step (h.1 2 3) (fun p11 =>
      step (h.1 0 3) (clash20 (h.2.2 3 0) p11) (fun p12 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (clash03 (h.2.2 3 1) p12) (clash13 (h.2.2 3 2) p4) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 2 3 1) (s 2 3 1)) (miss (a := x 2 3 2) (s 2 3 2)) (miss (a := x 2 3 3) (s 2 3 3)) (clash23 (h.2.1 2 4) p10))) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 3 1 2) (s 3 1 2)) (clash13 (h.2.2 1 3) p3) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 2 4 4) (s 2 4 4))) (clash02 (h.2.2 0 3) p0) (miss (a := x 2 0 4) (s 2 0 4)))) (clash13 (h.2.1 1 3) p3) (miss (a := x 1 3 4) (s 1 3 4))) (clash01 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (fun p3 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash03 (h.2.1 1 2) p3) (fun p4 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash31 (h.2.1 1 3) p4) (fun p5 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p3) (fun p6 =>
      step (h.1 2 4) (miss (a := x 2 4 0) (s 2 4 0)) (miss (a := x 2 4 1) (s 2 4 1)) (fun p7 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash03 (h.2.2 2 3) p2) (fun p8 =>
      step (h.1 3 4) (miss (a := x 3 4 0) (s 3 4 0)) (miss (a := x 3 4 1) (s 3 4 1)) (clash23 (h.2.2 4 2) p7) (miss (a := x 3 4 3) (s 3 4 3)) (clash24 (h.2.1 3 4) p8))) (clash04 (h.2.1 2 3) p6) (miss (a := x 2 4 4) (s 2 4 4))) (miss (a := x 2 0 4) (s 2 0 4)))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case214_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case214_regular_blue : Lines case214_blue 3 := by unfold Lines; decide

theorem case214_no_blue : ¬ ContainsLatin case214_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.2.1 1 3) (clash13 (h.1 1 0) p5) (miss (a := x 1 1 3) (s 1 1 3)) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (fun p8 =>
      step (h.1 4 3) (fun p9 =>
      step (h.1 1 3) (clash41 (h.2.2 3 0) p9) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p10 =>
      step (h.2.2 4 4) (clash24 (h.2.1 0 4) p2) (clash34 (h.2.1 1 4) p10) (clash04 (h.2.1 2 4) p6) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash23 (h.2.1 4 1) p8) (clash04 (h.2.2 3 2) p3) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 4 2 2) (s 4 2 2)) (clash14 (h.2.2 2 3) p7) (clash04 (h.2.2 2 4) p2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 4 3) p4))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p6) (clash01 (h.2.2 4 3) p4) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p7) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (clash02 (h.2.2 3 2) p3) (fun p10 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (clash23 (h.2.2 3 3) p10) (clash03 (h.2.2 4 3) p4)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p6) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p9) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p10 =>
      step (h.2.1 3 4) (clash23 (h.2.2 0 4) p6) (clash43 (h.2.2 1 4) p7) (miss (a := x 3 2 4) (s 3 2 4)) (clash13 (h.2.2 3 4) p10) (miss (a := x 3 4 4) (s 3 4 4)))) (clash01 (h.2.2 1 1) p1) (clash31 (h.2.2 1 2) p8) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p7) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (fun p10 =>
      step (h.1 4 3) (fun p11 =>
      step (h.1 3 3) (clash43 (h.2.2 3 0) p11) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p3) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p13 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash01 (h.2.1 3 2) p13) (miss (a := x 3 1 3) (s 3 1 3)) (clash31 (h.2.1 3 4) p12)) (clash13 (h.2.2 0 3) p5) (clash30 (h.2.1 3 4) p12))) (clash14 (h.2.2 3 1) p9) (clash24 (h.2.2 3 2) p10) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p7 =>
      step (h.1 1 1) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p8) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p9 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p8) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.2.1 3 4) (clash23 (h.2.2 0 4) p6) (clash43 (h.2.2 1 4) p10) (miss (a := x 3 2 4) (s 3 2 4)) (clash13 (h.2.2 3 4) p9) (miss (a := x 3 4 4) (s 3 4 4))))) (clash01 (h.2.1 1 1) p5) (clash21 (h.2.2 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p6))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p6) (clash02 (h.2.1 1 3) p5) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (miss (a := x 4 2 2) (s 4 2 2)) (fun p8 =>
      step (h.2.1 2 3) (miss (a := x 2 0 3) (s 2 0 3)) (clash02 (h.2.2 1 3) p1) (clash42 (h.2.2 2 3) p8) (fun p9 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (clash23 (h.2.2 3 3) p9) (fun p10 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (fun p11 =>
      step (h.1 1 1) (fun p12 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p12) (fun p13 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p12) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p14 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p15 =>
      step (h.1 2 2) (fun p16 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p16) (fun p17 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p2) (clash14 (h.2.2 3 1) p13) (clash24 (h.2.2 4 1) p17)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.1 2 2) p15) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 1 3) p1) (clash42 (h.2.2 1 4) p14))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p7)) (clash31 (h.2.2 1 1) p11) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash03 (h.2.2 2 1) p2) (miss (a := x 3 3 1) (s 3 3 1)) (clash31 (h.1 3 4) p10))) (miss (a := x 2 4 3) (s 2 4 3))) (clash14 (h.2.2 2 4) p7))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (clash01 (h.2.1 1 1) p5) (fun p7 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p7 =>
      step (h.1 3 2) (fun p8 =>
      step (h.1 2 2) (clash32 (h.2.2 2 0) p8) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p7) (fun p9 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 2 3) p9) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 2 2 4) (s 2 2 4))) (clash03 (h.2.2 2 1) p2) (clash13 (h.2.2 2 2) p7) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash02 (h.2.1 1 3) p5) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.2.1 1 3) (clash03 (h.1 1 0) p5) (miss (a := x 1 1 3) (s 1 1 3)) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (fun p8 =>
      step (h.1 4 3) (fun p9 =>
      step (h.1 4 4) (clash34 (h.2.1 4 0) p9) (clash24 (h.2.1 4 1) p8) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash41 (h.2.2 4 2) p10) (clash01 (h.2.2 4 3) p4) (fun p11 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p12 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p12) (fun p13 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p13) (fun p14 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p12) (clash02 (h.2.2 3 2) p3) (clash13 (h.2.1 2 3) p14) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.1 2 4) p6)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p11))) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash23 (h.2.1 4 1) p8) (clash04 (h.2.2 3 2) p3) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 4 2 2) (s 4 2 2)) (clash14 (h.2.2 2 3) p7) (clash04 (h.2.2 2 4) p2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 4 3) p4))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p6) (clash01 (h.2.2 4 3) p4) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p9) (fun p10 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash42 (h.2.2 3 1) p10) (clash02 (h.2.2 3 2) p3) (fun p11 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (clash23 (h.2.2 3 3) p11) (clash03 (h.2.2 4 3) p4)) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.2 3 2) p3) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p6) (fun p7 =>
      step (h.2.1 3 4) (clash23 (h.2.2 0 4) p6) (clash43 (h.2.2 1 4) p7) (miss (a := x 3 2 4) (s 3 2 4)) (fun p8 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p9 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p9) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p10) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p11) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p10) (fun p13 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (fun p14 =>
      step (h.1 2 2) (fun p15 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p15) (fun p16 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p17 =>
      step (h.1 3 2) (clash23 (h.2.2 2 0) p15) (clash12 (h.2.1 3 1) p17) (fun p18 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 3 2) p18) (fun p19 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p19) (clash43 (h.1 4 1) p7) (clash14 (h.2.2 2 3) p11) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash23 (h.2.2 0 4) p6)) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash13 (h.2.2 1 2) p10) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p14) (clash12 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p8)) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p9) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p3) (fun p10 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p11 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p7) (clash01 (h.2.1 3 2) p11) (miss (a := x 3 1 3) (s 3 1 3)) (clash31 (h.2.1 3 4) p10)) (clash13 (h.2.2 0 3) p5) (clash30 (h.2.1 3 4) p10))) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p7 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (fun p8 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash13 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p9 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.1 2 2) p7) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p11) (fun p12 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p8) (clash23 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (fun p15 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (fun p16 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p14) (clash24 (h.2.1 3 1) p16) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p12) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 2 2) p11) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4)))) (clash34 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (clash23 (h.2.1 2 3) p10) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.2 4 4) p4)) (clash21 (h.2.2 2 3) p10) (clash32 (h.2.1 1 4) p9)) (miss (a := x 2 2 4) (s 2 2 4)))) (clash21 (h.2.2 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p6) (clash02 (h.2.1 1 3) p5) (fun p7 =>
      step (h.2.1 4 2) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash43 (h.2.2 0 2) p8) (clash13 (h.2.2 0 3) p5) (fun p9 =>
      step (h.2.2 3 4) (clash24 (h.1 0 3) p3) (clash23 (h.2.1 1 4) p7) (miss (a := x 2 3 4) (s 2 3 4)) (clash03 (h.2.1 3 4) p9) (miss (a := x 4 3 4) (s 4 3 4)))) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash14 (h.2.2 4 2) p6))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash31 (h.2.1 1 1) p6) (fun p7 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p7 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p7) (fun p8 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 2 3) p8) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.1 1 3) p5) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 1 1) p5) (clash03 (h.2.2 2 1) p4) (miss (a := x 3 3 1) (s 3 3 1)) (fun p6 =>
      step (h.1 2 4) (fun p7 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p7) (clash34 (h.2.2 4 1) p6) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash41 (h.2.2 4 2) p8) (fun p9 =>
      step (h.1 1 0) (fun p10 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p10) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p12 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p7) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p12) (fun p13 =>
      step (h.1 3 2) (fun p14 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p14) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 3 4) p11)) (clash03 (h.2.2 2 1) p4) (clash13 (h.2.2 2 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 3) p9) (clash32 (h.2.1 1 4) p11))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (clash40 (h.2.1 1 3) p9) (miss (a := x 1 0 4) (s 1 0 4))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash32 (h.2.2 4 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash20 (h.2.1 4 3) p8) (fun p9 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash21 (h.2.1 4 3) p8) (clash01 (h.2.1 4 4) p9))) (clash14 (h.2.2 2 4) p7))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p6) (fun p7 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p7) (fun p8 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p8) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p8) (clash21 (h.2.1 2 3) p9) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (fun p11 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (fun p12 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (fun p13 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash10 (h.2.1 4 3) p13) (fun p14 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash34 (h.2.2 2 1) p12) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p9) (clash02 (h.2.1 4 4) p14))) (clash24 (h.2.2 1 4) p10)) (clash12 (h.2.1 3 2) p11) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p10))) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p8 =>
      step (h.2.2 3 4) (clash34 (h.1 0 3) p1) (clash23 (h.2.1 1 4) p7) (miss (a := x 2 3 4) (s 2 3 4)) (clash13 (h.2.1 3 4) p8) (miss (a := x 4 3 4) (s 4 3 4))))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p6) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 0 3) p7) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash14 (h.2.2 0 3) p7) (clash34 (h.2.2 0 4) p8))) (miss (a := x 1 0 4) (s 1 0 4))) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash14 (h.2.2 2 3) p7) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (fun p9 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash01 (h.2.1 4 3) p9) (clash21 (h.2.1 4 4) p8)) (clash20 (h.2.1 4 4) p8))) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 0) (clash10 (h.2.1 1 0) p5) (clash30 (h.2.1 1 1) p6) (miss (a := x 1 0 2) (s 1 0 2)) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 0 3) p7) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash14 (h.2.2 0 3) p7) (clash34 (h.2.2 0 4) p8))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (fun p7 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (fun p8 =>
      step (h.2.1 3 2) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 1 2) p5) (clash23 (h.2.2 2 2) p8) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 4 2) (s 3 4 2))) (clash12 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case214_partition : ∀ i j k, case214_red i j k + case214_blue i j k = 1 := by decide


def case214_twice (i j k : Fin 5) : ℕ :=
  (([1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case214_degree_two : Lines case214_twice 2 ∧ (∀ i j k, case214_twice i j k ≤ 2 * case214_blue i j k) ∧ (∀ i j k, case214_twice i j k = 2 ↔ i = 0 ∧ j = 4 ∧ k = 4) := by unfold Lines; decide

-- Class data row 472 (excluding the header)
def case472_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case472_regular_red : Lines case472_red 2 := by unfold Lines; decide

theorem case472_no_red : ¬ ContainsLatin case472_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p3 =>
      step (h.1 1 2) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p5 =>
      step (h.1 1 4) (clash24 (h.2.1 1 0) p4) (fun p6 =>
      step (h.1 0 4) (fun p7 =>
      step (h.1 0 3) (clash43 (h.2.1 0 0) p7) (fun p8 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash04 (h.2.2 3 1) p8) (clash14 (h.2.2 3 2) p5) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (clash10 (h.2.2 4 1) p6) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash13 (h.2.1 1 3) p3) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 2 1) (s 1 2 1)) (clash01 (h.2.2 2 2) p1) (miss (a := x 1 2 3) (s 1 2 3)) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p3 =>
      step (h.1 1 4) (fun p4 =>
      step (h.1 0 4) (clash10 (h.2.2 4 0) p4) (fun p5 =>
      step (h.1 0 3) (fun p6 =>
      step (h.1 1 2) (clash42 (h.2.1 1 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p7 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash23 (h.2.1 1 2) p7) (fun p8 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash03 (h.2.2 2 3) p2) (clash13 (h.2.2 3 3) p8) (miss (a := x 3 4 3) (s 3 4 3))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 2 3) (s 1 2 3)) (miss (a := x 1 2 4) (s 1 2 4))) (clash43 (h.2.1 0 1) p5) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (clash04 (h.2.1 1 1) p3) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case472_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case472_regular_blue : Lines case472_blue 3 := by unfold Lines; decide

theorem case472_no_blue : ¬ ContainsLatin case472_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (miss (a := x 1 0 1) (s 1 0 1)) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p8) (miss (a := x 1 2 2) (s 1 2 2)) (fun p9 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p6) (clash02 (h.2.2 1 1) p1) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p5) (fun p11 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p8) (clash02 (h.2.2 3 2) p3) (clash03 (h.2.1 2 3) p11) (miss (a := x 2 3 4) (s 2 3 4))) (clash10 (h.2.1 2 4) p10))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p7))) (clash01 (h.2.2 1 1) p1) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (fun p7 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash32 (h.1 3 1) p7) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash14 (h.2.2 2 1) p6) (clash34 (h.2.2 2 2) p8) (fun p9 =>
      step (h.1 2 2) (fun p10 =>
      step (h.1 2 1) (clash21 (h.2.1 2 0) p10) (clash02 (h.2.2 1 1) p1) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p12 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p10) (fun p13 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p13) (clash02 (h.2.2 3 2) p3) (fun p14 =>
      step (h.1 3 4) (fun p15 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p15) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash30 (h.2.1 3 1) p16) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (fun p17 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (fun p18 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (fun p19 =>
      step (h.1 4 4) (clash34 (h.2.2 4 0) p15) (clash24 (h.2.2 4 1) p13) (clash14 (h.2.1 4 2) p19) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash34 (h.2.2 1 3) p7) (clash24 (h.2.2 1 4) p11)) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 0 3) (s 4 0 3)) (clash34 (h.2.2 0 4) p17))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash23 (h.2.2 4 1) p13) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p11)) (clash12 (h.2.2 0 3) p5) (clash10 (h.2.1 2 4) p11))) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.2 2 2) p8) (clash42 (h.2.2 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 4 2 4) (s 4 2 4))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 4 3) p4)) (miss (a := x 1 2 2) (s 1 2 2)) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (miss (a := x 1 0 1) (s 1 0 1)) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p6) (clash02 (h.2.2 1 1) p1) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p5) (fun p8 =>
      step (h.2.1 3 4) (fun p9 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (fun p10 =>
      step (h.1 4 4) (fun p11 =>
      step (h.1 2 4) (clash42 (h.2.2 4 0) p11) (fun p12 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p12) (fun p13 =>
      step (h.1 2 2) (fun p14 =>
      step (h.1 3 2) (clash23 (h.2.2 2 0) p14) (miss (a := x 3 2 1) (s 3 2 1)) (fun p15 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash21 (h.2.1 3 2) p15) (fun p16 =>
      step (h.1 3 4) (clash43 (h.2.2 4 0) p11) (clash23 (h.2.2 4 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (clash14 (h.2.1 3 3) p16) (miss (a := x 3 4 4) (s 3 4 4))) (clash23 (h.2.2 1 4) p7)) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p13) (clash02 (h.2.1 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p7)) (clash04 (h.2.1 4 1) p10) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 0 3) (s 4 0 3)) (clash34 (h.2.2 0 4) p9)) (clash23 (h.2.2 1 4) p7) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4))) (clash10 (h.2.1 2 4) p7))) (clash01 (h.2.2 1 1) p1) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p7 =>
      step (h.1 1 3) (fun p8 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p8) (clash01 (h.2.2 1 1) p1) (fun p9 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p8) (miss (a := x 4 3 1) (s 4 3 1)) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 3 3) p3) (fun p10 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash43 (h.2.2 0 1) p11) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p13 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p15) (clash04 (h.2.1 4 1) p11) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash34 (h.2.1 2 1) p14) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (clash03 (h.2.1 2 2) p13) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 0 3) p5) (clash32 (h.2.2 0 4) p12))) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 0 3) (s 4 0 3)) (clash30 (h.2.1 4 4) p10))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash23 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p7))) (miss (a := x 1 2 2) (s 1 2 2)) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (miss (a := x 1 0 1) (s 1 0 1)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p6) (fun p7 =>
      step (h.2.1 2 2) (clash12 (h.2.2 0 2) p5) (miss (a := x 2 1 2) (s 2 1 2)) (fun p8 =>
      step (h.1 3 2) (fun p9 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p9) (fun p10 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p9) (clash34 (h.2.1 3 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p6) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p8) (miss (a := x 3 2 3) (s 3 2 3)) (clash13 (h.2.2 2 4) p7)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 4 2) (s 2 4 2)))) (clash01 (h.2.2 4 4) p4)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (clash02 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 3 3) (s 3 3 3)) (fun p8 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash32 (h.1 1 0) p5) (fun p9 =>
      step (h.2.1 2 4) (clash24 (h.1 2 0) p9) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (fun p11 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash34 (h.2.2 1 2) p11) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 1 4) p10)) (clash03 (h.2.2 1 3) p1) (clash23 (h.2.2 1 4) p10)) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 2 3 4) (s 2 3 4)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 4 0 2) (s 4 0 2)))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4))) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (miss (a := x 1 0 1) (s 1 0 1)) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (fun p7 =>
      step (h.2.2 1 1) (clash31 (h.1 0 1) p1) (clash01 (h.1 1 1) p6) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p9) (fun p10 =>
      step (h.1 2 4) (fun p11 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p11) (miss (a := x 2 2 1) (s 2 2 1)) (fun p12 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (clash24 (h.2.2 2 2) p12) (clash14 (h.2.2 2 3) p9) (miss (a := x 4 2 4) (s 4 2 4))) (clash12 (h.2.2 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash14 (h.2.1 2 1) p8) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p10))) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p10 =>
      step (h.2.1 3 3) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p5) (clash32 (h.2.2 0 3) p11) (fun p12 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p3) (clash24 (h.2.1 1 4) p9) (clash04 (h.2.1 2 4) p12) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 4 3) p10)) (clash24 (h.2.1 1 4) p9))) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (fun p6 =>
      step (h.1 1 3) (fun p7 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p7) (miss (a := x 4 3 1) (s 4 3 1)) (miss (a := x 4 3 2) (s 4 3 2)) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (fun p9 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash21 (h.2.1 4 2) p9) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 2 1) (fun p11 =>
      step (h.1 2 2) (clash12 (h.2.1 2 0) p11) (miss (a := x 2 2 1) (s 2 2 1)) (clash42 (h.2.2 2 2) p9) (fun p12 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (clash21 (h.2.2 2 3) p12) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p5) (clash20 (h.2.1 2 3) p12) (fun p15 =>
      step (h.2.1 3 4) (clash23 (h.2.2 0 4) p15) (clash43 (h.2.2 1 4) p10) (clash13 (h.2.2 2 4) p13) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4)))) (clash24 (h.2.1 1 4) p13))) (miss (a := x 2 2 4) (s 2 2 4))) (clash12 (h.2.2 1 1) p6) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p10))) (clash32 (h.2.1 4 3) p8) (miss (a := x 4 2 4) (s 4 2 4))) (clash04 (h.2.2 3 4) p3)) (clash13 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (clash02 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (clash24 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash12 (h.2.1 1 1) p5) (miss (a := x 1 2 2) (s 1 2 2)) (fun p6 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (clash12 (h.2.2 1 1) p5) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.2.1 3 4) (fun p8 =>
      step (h.1 4 0) (fun p9 =>
      step (h.1 1 0) (clash41 (h.2.2 0 0) p9) (miss (a := x 1 0 1) (s 1 0 1)) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p10) (clash01 (h.2.2 4 3) p4) (fun p11 =>
      step (h.1 1 3) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p10) (fun p13 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p14 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p12) (clash23 (h.2.2 3 1) p14) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash02 (h.2.2 3 2) p3) (clash03 (h.2.1 2 3) p13) (miss (a := x 2 3 4) (s 2 3 4))) (clash10 (h.2.1 2 4) p7)) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p11))) (clash20 (h.2.1 1 3) p6) (miss (a := x 1 0 4) (s 1 0 4))) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 0 3) (s 4 0 3)) (clash34 (h.2.2 0 4) p8)) (clash23 (h.2.2 1 4) p7) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4)))) (clash01 (h.2.2 2 4) p2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p6 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 1 2) p5) (fun p7 =>
      step (h.2.1 2 2) (fun p8 =>
      step (h.2.1 2 4) (clash24 (h.1 2 0) p8) (fun p9 =>
      step (h.2.2 1 1) (clash01 (h.2.1 0 1) p0) (clash21 (h.1 1 1) p5) (clash41 (h.1 2 1) p9) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 2 3 4) (s 2 3 4)) (clash12 (h.2.2 4 4) p6)) (miss (a := x 2 1 2) (s 2 1 2)) (clash32 (h.2.2 2 2) p7) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 4 2) (s 2 4 2))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2)))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash12 (h.2.1 1 1) p5) (miss (a := x 1 2 2) (s 1 2 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 1 3) (fun p8 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p8) (miss (a := x 1 0 1) (s 1 0 1)) (fun p9 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (clash12 (h.2.2 1 1) p5) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p9) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p11) (fun p12 =>
      step (h.1 4 0) (fun p13 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p8) (miss (a := x 4 3 1) (s 4 3 1)) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 3 3) p3) (fun p14 =>
      step (h.1 4 4) (clash04 (h.2.1 4 0) p13) (fun p15 =>
      step (h.2.2 2 1) (clash02 (h.2.1 0 1) p0) (clash12 (h.2.1 1 1) p5) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 3 2 1) (s 3 2 1)) (clash42 (h.2.1 4 1) p15)) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 0 3) (s 4 0 3)) (clash34 (h.2.2 0 4) p12))) (clash10 (h.2.1 2 4) p10))) (clash20 (h.2.1 1 3) p6) (miss (a := x 1 0 4) (s 1 0 4))) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p7))) (clash01 (h.2.2 2 4) p2)) (fun p5 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 1 2) p5) (fun p6 =>
      step (h.1 3 2) (fun p7 =>
      step (h.1 2 2) (clash32 (h.2.2 2 0) p7) (miss (a := x 2 2 1) (s 2 2 1)) (clash42 (h.2.2 2 2) p6) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p9 =>
      step (h.2.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 1 0) p1) (clash32 (h.2.2 2 0) p7) (miss (a := x 2 3 0) (s 2 3 0)) (fun p10 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p10) (fun p11 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p7) (clash43 (h.2.2 4 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash31 (h.2.2 4 3) p12) (fun p13 =>
      step (h.1 1 3) (fun p14 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p14) (miss (a := x 1 0 1) (s 1 0 1)) (clash10 (h.2.1 1 2) p5) (fun p15 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash40 (h.2.1 3 3) p12) (fun p16 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p5) (clash41 (h.2.1 3 3) p12) (clash01 (h.2.1 3 4) p16))) (miss (a := x 1 0 4) (s 1 0 4))) (clash23 (h.2.1 1 1) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p13))) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 2 2) (s 1 2 2)) (clash21 (h.2.2 2 3) p8) (clash01 (h.2.2 2 4) p2)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 2 2) p6) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p5 =>
      step (h.2.2 0 2) (clash12 (h.1 0 0) p0) (clash40 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (miss (a := x 2 2 1) (s 2 2 1)) (clash02 (h.2.1 2 2) p6) (fun p7 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p8 =>
      step (h.1 2 4) (fun p9 =>
      step (h.1 2 1) (clash41 (h.2.1 2 0) p9) (clash31 (h.2.1 2 1) p8) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (fun p11 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash34 (h.2.2 1 2) p11) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 1 4) p10)) (clash03 (h.2.2 1 3) p1) (clash23 (h.2.2 1 4) p10))) (clash34 (h.2.1 2 1) p8) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (clash23 (h.2.1 2 3) p7) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 4 0 2) (s 4 0 2))) (fun p5 =>
      step (h.2.1 3 3) (fun p6 =>
      step (h.2.2 4 2) (clash34 (h.2.1 0 2) p3) (clash32 (h.1 1 4) p5) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 3 4 2) (s 3 4 2)) (fun p7 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash41 (h.2.1 4 2) p7) (clash04 (h.2.2 1 3) p1) (fun p8 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash12 (h.2.1 3 2) p9) (miss (a := x 3 2 3) (s 3 2 3)) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p11 =>
      step (h.2.1 4 1) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 2 1) p11) (miss (a := x 4 3 1) (s 4 3 1)) (clash21 (h.1 4 4) p7)) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p5) (clash31 (h.2.2 2 4) p10))) (clash03 (h.2.2 1 3) p1) (clash43 (h.2.2 1 4) p8)))) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 4 3) p5)) (clash01 (h.2.2 4 4) p4))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 3) (fun p5 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p5) (miss (a := x 4 3 1) (s 4 3 1)) (miss (a := x 4 3 2) (s 4 3 2)) (fun p6 =>
      step (h.2.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 2 0) p2) (clash13 (h.2.2 3 0) p5) (fun p7 =>
      step (h.1 4 4) (clash34 (h.2.2 4 0) p7) (fun p8 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p7) (clash42 (h.2.2 4 1) p8) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p10 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p5) (miss (a := x 1 0 1) (s 1 0 1)) (fun p11 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p5) (fun p12 =>
      step (h.2.2 2 1) (clash02 (h.2.1 0 1) p0) (clash12 (h.2.1 1 1) p12) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 3 2 1) (s 3 2 1)) (clash42 (h.2.1 4 1) p8)) (clash01 (h.2.1 1 2) p11) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash40 (h.2.1 1 3) p10) (miss (a := x 1 0 4) (s 1 0 4))) (clash21 (h.2.2 4 4) p9))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash04 (h.2.2 3 4) p3)) (fun p5 =>
      step (h.2.1 3 1) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 1 1) (s 3 1 1)) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 3 1) p5) (fun p6 =>
      step (h.1 4 4) (fun p7 =>
      step (h.1 2 4) (clash42 (h.2.2 4 0) p7) (clash32 (h.2.2 4 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p9 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p5) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p9) (fun p10 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (fun p11 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.2 2 2) p11) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p13 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p5) (clash03 (h.2.1 2 2) p13) (clash23 (h.2.1 2 3) p12) (miss (a := x 2 3 4) (s 2 3 4))) (clash20 (h.2.1 2 3) p12) (clash40 (h.2.1 2 4) p8)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash13 (h.2.2 2 4) p10))) (clash21 (h.2.2 4 4) p8))) (clash34 (h.2.2 4 1) p6) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash13 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p9 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (clash12 (h.2.2 1 1) p6) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p11 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (fun p12 =>
      step (h.1 2 2) (fun p13 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p13) (fun p14 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p14) (fun p15 =>
      step (h.1 3 2) (clash23 (h.2.2 2 0) p13) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 2 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p17 =>
      step (h.2.1 4 1) (clash34 (h.2.2 0 1) p17) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 3 1) (s 4 3 1)) (clash24 (h.2.2 4 1) p14)) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p11) (clash20 (h.2.1 3 4) p16))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 2 2 1) (s 2 2 1)) (clash42 (h.2.2 2 2) p12) (clash12 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash14 (h.2.2 2 3) p8) (miss (a := x 4 2 4) (s 4 2 4))) (clash10 (h.2.1 2 4) p10))) (clash24 (h.2.1 1 3) p8) (clash01 (h.2.2 4 4) p2)) (clash32 (h.2.1 1 4) p7))) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p7) (fun p8 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (fun p10 =>
      step (h.1 3 3) (fun p11 =>
      step (h.1 3 2) (clash32 (h.2.1 3 0) p11) (miss (a := x 3 2 1) (s 3 2 1)) (fun p12 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p11) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.2.1 4 0) (clash14 (h.2.2 0 0) p5) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 2 0) (s 4 2 0)) (clash34 (h.2.2 3 0) p11) (clash24 (h.2.2 4 0) p14)) (clash32 (h.2.2 4 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p7) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash13 (h.2.2 2 4) p8)) (clash13 (h.2.2 3 1) p9) (clash23 (h.2.2 3 2) p10) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p8))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 1) (s 1 0 1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (clash02 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p5) (fun p10 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (clash12 (h.2.2 1 1) p8) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p10))) (clash13 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p6)) (clash41 (h.2.1 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash01 (h.2.2 1 1) p3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (fun p7 =>
      step (h.2.2 1 0) (clash10 (h.1 0 1) p3) (clash01 (h.2.1 1 0) p5) (fun p8 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p8) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p9) (fun p10 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p10) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash20 (h.2.1 2 3) p11) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p13) (fun p14 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash31 (h.2.2 3 1) p14) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p15 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash30 (h.2.1 3 1) p14) (miss (a := x 3 0 2) (s 3 0 2)) (fun p17 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p6) (clash01 (h.2.1 3 3) p17) (fun p18 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p12) (clash34 (h.2.2 1 4) p18) (miss (a := x 4 2 4) (s 4 2 4)) (clash14 (h.2.2 3 4) p15) (miss (a := x 4 4 4) (s 4 4 4)))) (clash23 (h.2.2 0 4) p12)) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p7) (clash32 (h.2.1 1 4) p15))) (clash23 (h.2.2 3 2) p10) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (clash23 (h.2.2 4 1) p9) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p7) (miss (a := x 3 4 4) (s 3 4 4)))) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 4 1 0) (s 4 1 0))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 1) (s 1 0 1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p7) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p8))) (clash01 (h.2.2 1 1) p3) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (clash31 (h.2.1 1 1) p6) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p7) (clash01 (h.2.2 4 3) p2) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (fun p9 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (fun p10 =>
      step (h.2.2 4 2) (clash04 (h.2.1 0 2) p0) (clash14 (h.2.1 1 2) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 3 4 2) (s 3 4 2)) (clash24 (h.2.1 4 2) p10)) (clash14 (h.2.2 2 3) p9) (miss (a := x 4 2 4) (s 4 2 4))) (clash42 (h.2.1 1 4) p8))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 0 1) (s 1 0 1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (clash02 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p5) (fun p10 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (clash12 (h.2.2 1 1) p8) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p10))) (clash13 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash41 (h.2.1 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash01 (h.2.2 1 1) p3) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p6) (clash01 (h.2.2 4 3) p2) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p7) (miss (a := x 1 2 2) (s 1 2 2)) (fun p9 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (fun p10 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p7) (clash23 (h.2.1 2 2) p10) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash30 (h.2.1 2 3) p11) (fun p12 =>
      step (h.1 2 1) (fun p13 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p13) (fun p14 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p10) (miss (a := x 3 2 3) (s 3 2 3)) (fun p15 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p6) (fun p16 =>
      step (h.2.1 4 3) (miss (a := x 4 0 3) (s 4 0 3)) (clash34 (h.2.2 1 3) p16) (clash14 (h.2.2 2 3) p9) (clash24 (h.2.2 3 3) p11) (miss (a := x 4 4 3) (s 4 4 3))) (clash21 (h.2.1 3 4) p15))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p8)) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p12))) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 4) p8))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 1) (s 1 0 1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p5) (fun p6 =>
      step (h.1 2 1) (fun p7 =>
      step (h.1 1 1) (clash21 (h.2.2 1 0) p7) (clash01 (h.2.2 1 1) p3) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p8) (clash01 (h.2.2 4 3) p2) (fun p9 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p10 =>
      step (h.1 1 3) (fun p11 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p7) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p13 =>
      step (h.2.1 4 1) (clash34 (h.2.2 0 1) p13) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 2 1) p10) (miss (a := x 4 3 1) (s 4 3 1)) (clash24 (h.2.2 4 1) p12)) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p6)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6)) (clash23 (h.2.1 1 1) p10) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash02 (h.2.1 1 3) p5) (clash42 (h.2.1 1 4) p9))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case472_partition : ∀ i j k, case472_red i j k + case472_blue i j k = 1 := by decide


def case472_twice (i j k : Fin 5) : ℕ :=
  (([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case472_degree_two : Lines case472_twice 2 ∧ (∀ i j k, case472_twice i j k ≤ 2 * case472_blue i j k) ∧ (∀ i j k, case472_twice i j k = 2 ↔ i = 4 ∧ j = 3 ∧ k = 3) := by unfold Lines; decide

-- Class data row 707 (excluding the header)
def case707_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case707_regular_red : Lines case707_red 2 := by unfold Lines; decide

theorem case707_no_red : ¬ ContainsLatin case707_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (clash01 (h.2.2 0 3) p0) (fun p3 =>
      step (h.1 1 2) (fun p4 =>
      step (h.1 1 4) (clash24 (h.2.1 1 0) p4) (fun p5 =>
      step (h.1 0 4) (fun p6 =>
      step (h.1 0 3) (clash43 (h.2.1 0 0) p6) (fun p7 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash41 (h.2.1 1 1) p5) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash13 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (clash03 (h.2.2 3 1) p7) (miss (a := x 3 3 2) (s 3 3 2)) (clash13 (h.2.2 3 3) p9) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (clash10 (h.2.2 4 1) p5) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash02 (h.2.1 1 4) p3)))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p3 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p5 =>
      step (h.1 1 4) (fun p6 =>
      step (h.1 0 4) (clash10 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 0 3) (fun p8 =>
      step (h.1 1 2) (clash42 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash12 (h.2.2 1 1) p4) (miss (a := x 2 1 2) (s 2 1 2)) (fun p10 =>
      step (h.1 2 2) (fun p11 =>
      step (h.1 2 3) (clash02 (h.2.2 3 0) p8) (miss (a := x 2 3 1) (s 2 3 1)) (miss (a := x 2 3 2) (s 2 3 2)) (miss (a := x 2 3 3) (s 2 3 3)) (fun p12 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (miss (a := x 4 3 1) (s 4 3 1)) (clash14 (h.2.2 3 2) p5) (miss (a := x 4 3 3) (s 4 3 3)) (clash24 (h.2.2 3 4) p12))) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 2 2 2) (s 2 2 2)) (miss (a := x 2 2 3) (s 2 2 3)) (clash12 (h.2.2 2 4) p9)) (miss (a := x 2 1 4) (s 2 1 4)))) (clash43 (h.2.1 0 1) p7) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (clash14 (h.2.1 1 1) p4) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash03 (h.2.1 1 3) p3) (miss (a := x 1 3 4) (s 1 3 4))) (clash01 (h.2.2 1 2) p1) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case707_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case707_regular_blue : Lines case707_blue 3 := by unfold Lines; decide

theorem case707_no_blue : ¬ ContainsLatin case707_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 3 1) (clash13 (h.2.2 0 1) p5) (clash03 (h.2.2 1 1) p1) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 3 1) (s 3 3 1)) (fun p6 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 1 1) p1) (miss (a := x 4 2 1) (s 4 2 1)) (fun p7 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash42 (h.2.2 3 1) p7) (clash02 (h.2.2 3 2) p3) (fun p8 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash30 (h.2.1 2 3) p8) (fun p9 =>
      step (h.1 2 4) (fun p10 =>
      step (h.1 2 1) (clash41 (h.2.1 2 0) p10) (miss (a := x 2 1 1) (s 2 1 1)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p5) (miss (a := x 3 0 2) (s 3 0 2)) (fun p13 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash23 (h.2.2 1 2) p11) (clash01 (h.2.1 3 3) p13) (miss (a := x 3 1 4) (s 3 1 4))) (clash23 (h.2.2 0 4) p9)) (clash12 (h.2.1 2 2) p11) (clash32 (h.2.1 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p9)) (clash32 (h.2.2 4 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p9))) (miss (a := x 2 3 4) (s 2 3 4))) (clash34 (h.2.2 4 1) p6))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p6 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash21 (h.1 1 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (fun p7 =>
      step (h.1 3 4) (fun p8 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p8) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p9) (clash02 (h.2.2 3 2) p3) (fun p10 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash30 (h.2.1 2 3) p10) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.1 2 1) p9) (fun p12 =>
      step (h.1 3 2) (clash42 (h.2.1 3 0) p8) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash32 (h.2.1 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4)))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (clash04 (h.2.1 3 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 4 0 1) (s 4 0 1)))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 1 2) (clash12 (h.1 1 0) p5) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.1 3 2) (fun p7 =>
      step (h.1 4 2) (clash34 (h.2.2 2 0) p7) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash23 (h.2.1 2 1) p9) (fun p10 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p7) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 3 2) p10) (miss (a := x 3 3 3) (s 3 3 3)) (fun p11 =>
      step (h.1 1 3) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p5) (miss (a := x 3 0 2) (s 3 0 2)) (fun p13 =>
      step (h.2.1 2 3) (clash32 (h.2.2 0 3) p13) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 2 3) p8) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 4 3) (s 2 4 3))) (clash30 (h.2.1 3 4) p11)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p11))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 2) p6) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash04 (h.2.2 2 4) p2)) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p6) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 4 2) p4)) (fun p5 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (fun p6 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash43 (h.2.2 1 2) p6) (fun p7 =>
      step (h.2.1 4 4) (fun p8 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p10 =>
      step (h.1 3 4) (fun p11 =>
      step (h.1 3 2) (clash42 (h.2.1 3 0) p11) (miss (a := x 3 2 1) (s 3 2 1)) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p13 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash21 (h.2.2 2 1) p13) (clash02 (h.2.1 1 2) p5) (fun p14 =>
      step (h.2.1 4 3) (clash43 (h.1 4 0) p8) (miss (a := x 4 1 3) (s 4 1 3)) (clash14 (h.2.2 2 3) p14) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 1 2 4) (s 1 2 4))) (clash32 (h.2.2 2 2) p12) (clash02 (h.2.1 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash04 (h.2.1 3 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash14 (h.2.1 3 3) p7) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 0 2) (s 3 0 2)) (clash10 (h.2.1 3 3) p7) (clash43 (h.2.2 0 4) p8)) (clash42 (h.2.2 0 4) p8)) (clash24 (h.1 4 1) p6) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash12 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p6 =>
      step (h.2.2 4 2) (clash34 (h.2.1 0 2) p3) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash42 (h.2.1 1 2) p7) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (fun p9 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (fun p10 =>
      step (h.2.1 3 1) (clash13 (h.2.2 0 1) p5) (clash21 (h.1 3 1) p10) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 3 1) (s 3 3 1)) (fun p11 =>
      step (h.2.2 4 3) (clash14 (h.2.1 0 3) p1) (clash23 (h.1 1 4) p7) (miss (a := x 2 4 3) (s 2 4 3)) (clash13 (h.1 3 4) p11) (miss (a := x 4 4 3) (s 4 4 3)))) (clash23 (h.2.2 2 2) p9) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (clash12 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 3 4 2) (s 3 4 2)) (clash04 (h.2.1 4 2) p6))) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash02 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (clash12 (h.2.2 2 2) p9) (fun p10 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p10) (fun p11 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p3) (clash14 (h.2.1 1 4) p7) (clash04 (h.2.1 2 4) p11) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash14 (h.2.1 1 4) p7))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash02 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 1 1) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p8) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (fun p10 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p8) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p10) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p12 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (clash23 (h.2.1 2 2) p10) (clash03 (h.2.1 2 3) p12) (miss (a := x 2 3 4) (s 2 3 4))) (clash10 (h.2.1 2 4) p11))) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (clash41 (h.2.1 1 4) p7))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 3 0) (s 2 3 0)) (fun p6 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p6) (clash34 (h.2.2 4 1) p7) (fun p8 =>
      step (h.2.2 0 2) (clash12 (h.1 0 0) p0) (clash02 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 3 0 2) (s 3 0 2)) (clash40 (h.2.1 4 2) p8)) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4)))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p9) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (fun p10 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (fun p11 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (clash34 (h.2.2 0 3) p11) (fun p12 =>
      step (h.1 2 0) (fun p13 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p13) (fun p14 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p14) (clash02 (h.2.2 3 2) p3) (fun p15 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.2 2 1) p8) (fun p16 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p16) (miss (a := x 2 1 3) (s 2 1 3)) (fun p17 =>
      step (h.1 3 2) (fun p18 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p18) (clash23 (h.2.2 4 1) p14) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p16) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2))) (clash32 (h.2.1 2 3) p15) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p11) (clash42 (h.2.2 0 4) p12))) (clash30 (h.2.1 3 4) p10))) (clash23 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p6)) (clash02 (h.2.1 1 2) p5) (clash12 (h.2.1 1 3) p7) (miss (a := x 1 2 4) (s 1 2 4))) (clash41 (h.2.1 1 4) p6))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 2) (clash02 (h.1 1 0) p5) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.1 3 2) (fun p7 =>
      step (h.1 4 2) (clash34 (h.2.2 2 0) p7) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash23 (h.2.1 2 1) p9) (fun p10 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p10) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash14 (h.2.1 1 3) p12) (fun p13 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p14 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p15 =>
      step (h.1 2 4) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p15) (fun p17 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p7) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 3 2) p10) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.1 3 4) p17))) (clash24 (h.2.1 2 1) p9) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p11)) (clash10 (h.2.1 2 4) p11)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p13))) (clash21 (h.2.2 1 4) p11))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 2) p6) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash04 (h.2.2 2 4) p2)) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p6) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 4 2) p4)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.2.1 1 0) (clash20 (h.1 1 0) p5) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p6) (fun p7 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash42 (h.2.2 3 1) p7) (fun p8 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p8) (miss (a := x 2 1 3) (s 2 1 3)) (fun p9 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash14 (h.2.1 1 3) p10) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.2 2 1) p11) (clash32 (h.2.1 2 2) p8) (fun p13 =>
      step (h.1 2 0) (fun p14 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p14) (fun p15 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 3 2) p8) (miss (a := x 3 3 3) (s 3 3 3)) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (fun p17 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p17) (miss (a := x 4 1 3) (s 4 1 3)) (clash24 (h.2.2 2 3) p13) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 4 3) (s 4 4 3))) (clash30 (h.2.1 3 4) p16))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p9)) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p13) (clash10 (h.2.1 2 4) p9)) (miss (a := x 2 2 4) (s 2 2 4)))) (clash02 (h.2.1 1 2) p5) (clash12 (h.2.1 1 3) p10) (miss (a := x 1 2 4) (s 1 2 4))) (clash21 (h.2.2 1 4) p9))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 1 4 0) (s 1 4 0))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p7) (clash02 (h.2.2 3 2) p3) (fun p8 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash30 (h.2.1 2 3) p8) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (fun p10 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (fun p11 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (fun p12 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash43 (h.2.2 1 1) p12) (fun p13 =>
      step (h.1 2 1) (fun p14 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p14) (fun p15 =>
      step (h.2.1 3 1) (clash03 (h.2.2 0 1) p0) (clash43 (h.2.2 1 1) p12) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 4 1) p15)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 1 1) (s 2 1 1)) (clash32 (h.2.2 1 2) p13) (miss (a := x 2 1 3) (s 2 1 3)) (clash12 (h.2.2 1 4) p6)) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 1 4) (s 3 1 4))) (clash01 (h.2.1 4 2) p11) (miss (a := x 4 1 3) (s 4 1 3)) (clash14 (h.2.2 1 4) p6)) (clash34 (h.2.2 0 3) p10) (clash24 (h.2.2 0 4) p9)) (clash23 (h.2.2 0 4) p9))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash13 (h.2.1 1 4) p6))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p7 =>
      step (h.2.1 3 3) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (clash34 (h.2.2 0 3) p8) (fun p9 =>
      step (h.1 2 0) (fun p10 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p10) (fun p11 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p11) (clash02 (h.2.2 3 2) p3) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.2 2 1) p7) (fun p13 =>
      step (h.1 2 1) (clash01 (h.2.1 2 0) p10) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p13) (miss (a := x 2 1 3) (s 2 1 3)) (fun p14 =>
      step (h.1 1 1) (fun p15 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p15) (clash23 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p16 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p13) (miss (a := x 3 2 3) (s 3 2 3)) (fun p17 =>
      step (h.1 3 3) (fun p18 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p18) (clash23 (h.2.2 4 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p6) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p16)))) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (clash21 (h.2.2 1 4) p14))) (clash32 (h.2.1 2 3) p12) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p8) (clash42 (h.2.2 0 4) p9))) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 4 3) p6)) (clash02 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p7) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p9) (miss (a := x 3 2 3) (s 3 2 3)) (fun p10 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (fun p11 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p11) (fun p12 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p12) (clash14 (h.2.2 1 4) p6) (clash34 (h.2.2 2 4) p10) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash20 (h.2.1 3 4) p10))) (clash42 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash14 (h.2.1 1 4) p6)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (fun p6 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p7 =>
      step (h.2.2 0 0) (clash10 (h.1 0 0) p0) (clash20 (h.1 1 0) p5) (fun p8 =>
      step (h.1 2 1) (clash01 (h.2.1 2 0) p8) (miss (a := x 2 1 1) (s 2 1 1)) (clash42 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p9 =>
      step (h.1 1 1) (fun p10 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p10) (fun p11 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p11) (clash02 (h.2.1 1 2) p5) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p12) (fun p13 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p8) (fun p14 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (clash21 (h.1 4 1) p6) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 3 1) p11) (clash24 (h.2.2 4 1) p14)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p9))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (clash21 (h.2.2 1 4) p9))) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (clash43 (h.2.2 1 2) p6) (clash03 (h.2.2 1 3) p1) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 1) (clash01 (h.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.2 2 1) p4) (fun p6 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p6) (fun p7 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (fun p8 =>
      step (h.2.1 1 4) (miss (a := x 1 0 4) (s 1 0 4)) (clash21 (h.2.2 1 4) p8) (miss (a := x 1 2 4) (s 1 2 4)) (clash14 (h.1 1 3) p6) (clash01 (h.2.2 4 4) p2))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 4 1) (s 1 4 1))) (fun p5 =>
      step (h.2.1 1 0) (clash10 (h.1 1 0) p5) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p6) (fun p7 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash42 (h.2.2 3 1) p7) (fun p8 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p8) (miss (a := x 2 1 3) (s 2 1 3)) (fun p9 =>
      step (h.2.1 1 4) (miss (a := x 1 0 4) (s 1 0 4)) (clash21 (h.2.2 1 4) p9) (miss (a := x 1 2 4) (s 1 2 4)) (clash04 (h.1 1 3) p6) (clash01 (h.2.2 4 4) p2))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 1 4 0) (s 1 4 0))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash01 (h.1 1 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (fun p6 =>
      step (h.2.2 1 0) (clash10 (h.1 0 1) p3) (clash01 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p7) (fun p8 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p8) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.1 2 1) p8) (clash32 (h.2.1 2 2) p9) (fun p10 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p10) (fun p11 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (fun p12 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p4) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p10) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (fun p14 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p15 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash23 (h.2.1 1 1) p15) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p16 =>
      step (h.2.1 3 4) (clash14 (h.1 3 0) p6) (miss (a := x 3 1 4) (s 3 1 4)) (clash43 (h.2.2 2 4) p13) (clash13 (h.2.2 3 4) p16) (miss (a := x 3 4 4) (s 3 4 4)))) (clash31 (h.2.2 2 2) p14) (clash21 (h.2.2 2 3) p10) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (clash43 (h.2.2 2 4) p13))) (clash24 (h.2.2 0 4) p11))) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 4 1 0) (s 4 1 0))) (miss (a := x 4 0 1) (s 4 0 1))) (fun p5 =>
      step (h.2.1 3 1) (clash13 (h.2.2 0 1) p5) (clash03 (h.2.2 1 1) p3) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 3 1) (s 3 3 1)) (fun p6 =>
      step (h.1 2 4) (fun p7 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.1 1 0) p5) (clash40 (h.2.1 2 0) p7) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (clash32 (h.2.2 4 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.2.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 3 0) (s 2 3 0)) (fun p7 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p4) (clash12 (h.2.2 3 1) p6) (clash01 (h.1 2 4) p7))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (fun p7 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.1 1 0) p5) (fun p8 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p9 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p10) (clash01 (h.2.2 4 3) p2) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash12 (h.2.2 2 2) p10) (fun p12 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p13 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p8) (clash34 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p11)) (clash32 (h.2.2 3 2) p7) (clash23 (h.2.1 2 3) p12) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 4) (s 2 2 4)))) (clash12 (h.2.1 1 3) p9) (miss (a := x 1 2 4) (s 1 2 4))) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash42 (h.2.1 1 2) p10) (fun p11 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash12 (h.2.1 2 2) p12) (clash12 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash12 (h.2.2 1 4) p9)) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 3) p2) (clash14 (h.2.1 1 4) p9))) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 1 1) p3) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 3 1) p6) (fun p7 =>
      step (h.1 3 4) (fun p8 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p8) (clash42 (h.2.2 4 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p6) (clash42 (h.2.1 1 2) p10) (fun p11 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash21 (h.2.1 1 3) p11) (fun p12 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p13 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p6) (fun p14 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p8) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 3 2) p14) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (clash03 (h.2.1 2 3) p13) (miss (a := x 2 3 4) (s 2 3 4))) (clash40 (h.2.1 2 4) p9))) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 3) p2) (clash21 (h.2.2 4 4) p9))) (clash43 (h.2.2 4 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4)))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (clash31 (h.2.1 3 2) p7) (fun p8 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash31 (h.2.2 1 3) p8) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash02 (h.2.1 1 1) p5) (clash42 (h.2.1 1 2) p10) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p5) (miss (a := x 3 0 2) (s 3 0 2)) (clash10 (h.2.1 3 3) p8) (fun p12 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (clash32 (h.2.1 3 2) p7) (miss (a := x 3 2 3) (s 3 2 3)) (clash02 (h.2.1 3 4) p12))) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 3) p2) (clash14 (h.2.1 1 4) p9))) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case707_partition : ∀ i j k, case707_red i j k + case707_blue i j k = 1 := by decide


def case707_twice (i j k : Fin 5) : ℕ :=
  (([0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case707_degree_two : Lines case707_twice 2 ∧ (∀ i j k, case707_twice i j k ≤ 2 * case707_blue i j k) ∧ (∀ i j k, case707_twice i j k = 2 ↔ i = 0 ∧ j = 0 ∧ k = 1) := by unfold Lines; decide

-- Class data row 783 (excluding the header)
def case783_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case783_regular_red : Lines case783_red 2 := by unfold Lines; decide

theorem case783_no_red : ¬ ContainsLatin case783_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (clash01 (h.2.2 0 3) p0) (fun p3 =>
      step (h.1 1 2) (fun p4 =>
      step (h.1 1 4) (clash24 (h.2.1 1 0) p4) (fun p5 =>
      step (h.1 0 4) (fun p6 =>
      step (h.1 0 3) (clash43 (h.2.1 0 0) p6) (fun p7 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash41 (h.2.1 1 1) p5) (fun p8 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash13 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash02 (h.2.2 3 1) p7) (miss (a := x 2 3 2) (s 2 3 2)) (miss (a := x 2 3 3) (s 2 3 3)) (fun p10 =>
      step (h.2.2 2 4) (miss (a := x 0 2 4) (s 0 2 4)) (clash02 (h.2.1 1 4) p3) (clash32 (h.2.1 2 4) p10) (miss (a := x 3 2 4) (s 3 2 4)) (miss (a := x 4 2 4) (s 4 2 4)))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (clash10 (h.2.2 4 1) p5) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash02 (h.2.1 1 4) p3)))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p3 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p5 =>
      step (h.1 1 4) (fun p6 =>
      step (h.1 0 4) (clash10 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 0 3) (fun p8 =>
      step (h.1 1 2) (clash42 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p10 =>
      step (h.2.2 3 1) (clash43 (h.2.1 0 1) p7) (miss (a := x 1 3 1) (s 1 3 1)) (clash23 (h.2.1 2 1) p10) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 4 3 1) (s 4 3 1))) (miss (a := x 2 2 2) (s 2 2 2)) (miss (a := x 2 2 3) (s 2 2 3)) (clash12 (h.2.2 2 4) p9))) (clash43 (h.2.1 0 1) p7) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (clash14 (h.2.1 1 1) p4) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash03 (h.2.1 1 3) p3) (miss (a := x 1 3 4) (s 1 3 4))) (clash01 (h.2.2 1 2) p1) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case783_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case783_regular_blue : Lines case783_blue 3 := by unfold Lines; decide

theorem case783_no_blue : ¬ ContainsLatin case783_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 2 1) (clash12 (h.2.2 0 1) p5) (clash02 (h.2.2 1 1) p1) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 2 3 1) (s 2 3 1)) (fun p6 =>
      step (h.1 3 4) (fun p7 =>
      step (h.1 3 1) (clash41 (h.2.1 3 0) p7) (clash03 (h.2.2 1 1) p1) (fun p8 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash12 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (clash10 (h.2.1 3 2) p8) (miss (a := x 4 0 2) (s 4 0 2))) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 1 4) (s 3 1 4))) (clash23 (h.2.2 4 1) p6) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4)))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p6 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash21 (h.1 1 0) p5) (fun p7 =>
      step (h.1 2 4) (fun p8 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p8) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p9 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p8) (miss (a := x 2 2 1) (s 2 2 1)) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash21 (h.2.1 2 2) p10) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p10) (fun p12 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p13 =>
      step (h.1 1 3) (fun p14 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p14) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p15 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 0 2) p5) (clash20 (h.2.1 3 3) p12) (fun p16 =>
      step (h.2.1 4 4) (clash34 (h.2.2 0 4) p16) (clash24 (h.2.2 1 4) p11) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash41 (h.2.1 1 4) p6)) (clash23 (h.2.1 1 1) p13) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p6)) (clash02 (h.2.1 1 2) p5) (clash31 (h.2.2 2 3) p12) (miss (a := x 1 2 4) (s 1 2 4))) (clash03 (h.2.2 2 4) p2))) (clash32 (h.2.1 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.1 2 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1)))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 1 2) (clash12 (h.1 1 0) p5) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p6) (fun p7 =>
      step (h.1 2 2) (fun p8 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p8) (miss (a := x 2 3 1) (s 2 3 1)) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash31 (h.2.1 2 2) p9) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p11 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p8) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.1 4 4) (clash34 (h.2.2 4 0) p13) (clash24 (h.2.2 4 1) p12) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash23 (h.2.2 4 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (clash24 (h.2.1 3 3) p7) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p10)) (clash10 (h.2.1 2 4) p10))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p6) (clash32 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (clash03 (h.2.2 2 4) p2)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 4 2) p4)) (fun p5 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash21 (h.1 1 0) p5) (fun p6 =>
      step (h.2.1 2 3) (clash13 (h.1 2 0) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p8 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (fun p9 =>
      step (h.1 3 1) (fun p10 =>
      step (h.1 4 2) (fun p11 =>
      step (h.1 4 4) (clash24 (h.2.1 4 0) p11) (fun p12 =>
      step (h.1 3 4) (clash14 (h.2.1 3 0) p10) (clash43 (h.2.2 4 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash31 (h.2.2 4 3) p13) (fun p14 =>
      step (h.1 1 1) (clash31 (h.2.2 1 0) p10) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p15 =>
      step (h.1 1 3) (fun p16 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p16) (miss (a := x 2 3 1) (s 2 3 1)) (fun p17 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash43 (h.2.1 4 1) p12) (clash24 (h.2.2 3 2) p17) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash23 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p14)) (clash41 (h.2.1 1 4) p14))) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash14 (h.2.2 2 1) p8) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (clash04 (h.2.2 2 4) p2)) (clash03 (h.2.2 1 1) p1) (clash21 (h.2.1 3 2) p9) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 1 4) (s 3 1 4))) (clash23 (h.2.2 2 3) p7) (clash03 (h.2.2 2 4) p2)) (clash02 (h.2.1 1 2) p5) (clash21 (h.2.2 2 3) p7) (miss (a := x 1 2 4) (s 1 2 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash12 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p6 =>
      step (h.1 1 1) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p7) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p8 =>
      step (h.1 3 1) (clash13 (h.2.2 1 0) p7) (fun p9 =>
      step (h.1 3 3) (fun p10 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p10) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (clash30 (h.2.1 2 3) p11) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash32 (h.2.2 1 1) p9) (fun p13 =>
      step (h.1 2 2) (fun p14 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p14) (fun p15 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p10) (clash14 (h.2.1 3 1) p9) (miss (a := x 3 4 2) (s 3 4 2)) (fun p16 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p17 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 1 2) p13) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash14 (h.2.2 4 2) p17)) (clash31 (h.2.2 4 3) p16) (clash01 (h.2.2 4 4) p4)) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.1 2 2) p13) (clash32 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p12))) (miss (a := x 2 3 4) (s 2 3 4))) (clash13 (h.2.1 3 1) p9) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p8)) (clash01 (h.2.1 3 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 1 4) (s 3 1 4)))) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 1 3) (fun p8 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p8) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (clash30 (h.2.1 2 3) p9) (fun p10 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (fun p11 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p14) (miss (a := x 2 2 1) (s 2 2 1)) (fun p15 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash21 (h.2.2 2 2) p15) (fun p16 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p17 =>
      step (h.1 3 1) (fun p18 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash02 (h.2.1 3 2) p6) (clash13 (h.2.2 2 3) p16) (fun p19 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p10) (clash14 (h.2.2 1 4) p7) (clash34 (h.2.2 2 4) p19) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash23 (h.2.2 1 1) p13) (clash01 (h.2.1 3 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 1 4) (s 3 1 4))) (clash24 (h.2.1 1 3) p16) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 2 4) (s 1 2 4))) (clash32 (h.2.1 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash14 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash42 (h.2.2 1 2) p12) (miss (a := x 2 1 3) (s 2 1 3)) (clash12 (h.2.2 1 4) p7)) (clash04 (h.2.2 1 3) p1) (clash14 (h.2.2 1 4) p7)) (clash24 (h.2.2 0 4) p10))) (miss (a := x 2 3 4) (s 2 3 4))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash13 (h.2.1 1 4) p7))) (miss (a := x 4 0 2) (s 4 0 2))) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash02 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p9 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (fun p10 =>
      step (h.1 3 4) (fun p11 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash31 (h.2.1 1 0) p6) (miss (a := x 2 1 0) (s 2 1 0)) (clash41 (h.2.1 3 0) p11) (miss (a := x 4 1 0) (s 4 1 0))) (clash34 (h.2.1 3 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p8) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p3)) (clash42 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash14 (h.2.1 1 4) p7))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash02 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 1 1) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p8) (fun p9 =>
      step (h.1 3 3) (fun p10 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p2) (clash14 (h.2.2 3 1) p9) (fun p11 =>
      step (h.1 2 4) (fun p12 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p12) (miss (a := x 2 2 1) (s 2 2 1)) (fun p13 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p10) (miss (a := x 2 3 1) (s 2 3 1)) (clash23 (h.2.1 2 2) p13) (fun p14 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p13) (clash13 (h.2.2 2 3) p6) (fun p15 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 0 2) p5) (fun p16 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p10) (clash43 (h.2.2 4 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash04 (h.2.1 3 3) p16) (miss (a := x 3 4 4) (s 3 4 4))) (clash20 (h.2.1 3 4) p15))) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.2 4 1) p11) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7))) (clash13 (h.2.2 3 1) p9) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p3)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (clash41 (h.2.1 1 4) p7))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 0 2) (clash12 (h.1 0 0) p0) (clash02 (h.1 1 0) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p6 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash02 (h.2.1 3 2) p6) (fun p8 =>
      step (h.1 3 4) (fun p9 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p9) (clash13 (h.2.1 3 1) p7) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (fun p10 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p11 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p11) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p12) (clash01 (h.2.2 4 3) p4) (fun p13 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p14 =>
      step (h.1 2 2) (fun p15 =>
      step (h.2.1 4 0) (clash14 (h.2.2 0 0) p5) (miss (a := x 4 1 0) (s 4 1 0)) (clash24 (h.2.2 2 0) p15) (miss (a := x 4 3 0) (s 4 3 0)) (clash34 (h.2.2 4 0) p9)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p12) (clash32 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash41 (h.2.1 1 4) p13))) (clash31 (h.2.2 2 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p10))) (clash14 (h.2.1 3 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 2 4) p2)) (clash01 (h.2.1 3 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 4 0 2) (s 4 0 2))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p9) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 3 2) p3) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash30 (h.2.1 2 3) p10) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 0 2) p5) (fun p12 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p12) (clash14 (h.2.2 1 3) p7) (miss (a := x 4 2 3) (s 4 2 3)) (clash24 (h.2.2 3 3) p10) (miss (a := x 4 4 3) (s 4 4 3))) (clash23 (h.2.2 0 4) p11))) (miss (a := x 2 3 4) (s 2 3 4))) (clash23 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p6)) (clash02 (h.2.1 1 2) p5) (clash12 (h.2.1 1 3) p7) (miss (a := x 1 2 4) (s 1 2 4))) (clash41 (h.2.1 1 4) p6))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 2) (clash02 (h.1 1 0) p5) (miss (a := x 1 1 2) (s 1 1 2)) (fun p6 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p6) (fun p7 =>
      step (h.1 2 2) (fun p8 =>
      step (h.1 2 3) (clash23 (h.2.1 2 0) p8) (miss (a := x 2 3 1) (s 2 3 1)) (fun p9 =>
      step (h.1 4 2) (clash24 (h.2.2 2 0) p8) (fun p10 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash23 (h.2.1 4 1) p10) (clash24 (h.2.2 3 2) p9) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (clash04 (h.2.2 2 4) p2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p6) (clash32 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (clash03 (h.2.2 2 4) p2)) (miss (a := x 1 3 2) (s 1 3 2)) (clash01 (h.2.2 4 2) p4)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.2.1 1 0) (clash20 (h.1 1 0) p5) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (miss (a := x 2 3 1) (s 2 3 1)) (fun p7 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (fun p8 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (clash43 (h.2.2 3 1) p8) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 0 2) p5) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p10) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p13) (clash34 (h.2.1 4 1) p8) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash14 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p11)) (clash31 (h.2.1 2 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p11))) (clash30 (h.2.1 3 4) p9))) (clash24 (h.2.2 3 2) p7) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 4 0) (s 1 4 0))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p9 =>
      step (h.1 2 4) (fun p10 =>
      step (h.2.1 4 0) (clash14 (h.2.2 0 0) p5) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p2) (miss (a := x 4 3 0) (s 4 3 0)) (clash24 (h.2.2 4 0) p10)) (clash14 (h.2.1 2 1) p9) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash42 (h.2.2 1 2) p8) (miss (a := x 2 1 3) (s 2 1 3)) (clash12 (h.2.2 1 4) p6)) (clash04 (h.2.2 1 3) p1) (clash14 (h.2.2 1 4) p6)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash13 (h.2.1 1 4) p6))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p7 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (clash14 (h.2.2 2 1) p7) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (fun p8 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (fun p9 =>
      step (h.2.2 4 2) (clash34 (h.2.1 0 2) p3) (clash04 (h.2.1 1 2) p5) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 3 4 2) (s 3 4 2)) (clash14 (h.2.1 4 2) p9)) (clash04 (h.2.2 1 3) p1) (clash21 (h.2.1 4 4) p8))) (clash02 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p7) (fun p9 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p9) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p10) (fun p11 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p3) (clash14 (h.2.1 1 4) p6) (clash04 (h.2.1 2 4) p11) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash14 (h.2.1 1 4) p6)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3))) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.2.2 0 0) (clash10 (h.1 0 0) p0) (clash20 (h.1 1 0) p5) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 3 0 0) (s 3 0 0)) (fun p6 =>
      step (h.1 4 4) (clash04 (h.2.1 4 0) p6) (fun p7 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (clash42 (h.2.1 4 1) p7) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (fun p8 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (fun p9 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash43 (h.2.1 4 1) p7) (clash13 (h.2.1 4 2) p9) (fun p10 =>
      step (h.2.1 2 1) (clash02 (h.2.2 0 1) p0) (fun p11 =>
      step (h.1 3 1) (fun p12 =>
      step (h.1 1 1) (clash31 (h.2.2 1 0) p12) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (clash01 (h.2.2 1 3) p1) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p14 =>
      step (h.1 3 4) (clash14 (h.2.1 3 0) p12) (clash43 (h.2.2 4 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p14) (miss (a := x 3 4 4) (s 3 4 4))) (clash14 (h.2.1 1 4) p13))) (clash23 (h.2.2 1 1) p11) (clash43 (h.2.2 1 2) p9) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 2 3 1) (s 2 3 1)) (clash42 (h.2.2 4 1) p7)) (miss (a := x 4 3 4) (s 4 3 4))) (clash04 (h.2.2 1 3) p1) (clash21 (h.2.1 4 4) p8))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 1) (clash01 (h.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.2 2 1) p4) (fun p6 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p6) (fun p7 =>
      step (h.1 2 3) (fun p8 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p8) (fun p9 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p4) (clash14 (h.2.2 3 1) p6) (clash24 (h.2.2 4 1) p9)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 2 3 1) (s 2 3 1)) (clash42 (h.2.2 3 2) p7) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 1 4 1) (s 1 4 1))) (fun p5 =>
      step (h.2.1 1 0) (clash10 (h.1 1 0) p5) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (miss (a := x 2 3 1) (s 2 3 1)) (fun p7 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (fun p8 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (clash43 (h.2.2 3 1) p8) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p10) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.2.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 1 0) p3) (miss (a := x 3 2 0) (s 3 2 0)) (clash13 (h.2.2 3 0) p6) (clash23 (h.2.2 4 0) p13)) (clash14 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash31 (h.2.1 2 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p11))) (clash30 (h.2.1 3 4) p9))) (clash24 (h.2.2 3 2) p7) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 4 0) (s 1 4 0))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 4 0) (clash14 (h.2.2 0 0) p5) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p4) (miss (a := x 4 3 0) (s 4 3 0)) (fun p6 =>
      step (h.1 2 4) (clash42 (h.2.2 4 0) p6) (fun p7 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash01 (h.1 1 0) p5) (clash40 (h.2.1 2 1) p7) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2))) (fun p5 =>
      step (h.2.1 2 1) (clash12 (h.2.2 0 1) p5) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 2 3 1) (s 2 3 1)) (fun p6 =>
      step (h.2.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 2 0) p4) (fun p7 =>
      step (h.1 1 3) (clash21 (h.2.2 3 0) p7) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p8 =>
      step (h.1 3 3) (clash23 (h.2.2 3 0) p7) (fun p9 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash34 (h.2.2 3 1) p9) (fun p10 =>
      step (h.1 4 4) (fun p11 =>
      step (h.2.2 0 0) (clash20 (h.1 0 0) p0) (clash10 (h.1 1 0) p5) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 3 0 0) (s 3 0 0)) (clash40 (h.2.1 4 0) p11)) (clash24 (h.2.2 4 1) p6) (clash34 (h.2.1 4 2) p10) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p8))) (clash10 (h.1 2 4) p6))) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 3 3) (fun p7 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p7) (fun p8 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p4) (clash14 (h.2.2 3 1) p6) (clash34 (h.2.2 4 1) p8)) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 3 1) p6) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (fun p7 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p3) (clash31 (h.2.1 3 1) p7) (fun p8 =>
      step (h.1 3 4) (fun p9 =>
      step (h.2.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 1 0) (s 2 1 0)) (fun p10 =>
      step (h.1 4 2) (clash24 (h.2.2 2 0) p10) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 2 3) (s 4 2 3)) (fun p11 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash12 (h.2.1 3 2) p8) (fun p12 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p13) (clash01 (h.2.2 4 3) p2) (fun p14 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (fun p15 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash34 (h.2.2 1 2) p8) (clash14 (h.2.2 1 3) p15) (clash21 (h.2.1 4 4) p11)) (clash41 (h.2.1 1 4) p14))) (clash31 (h.2.2 2 3) p12) (miss (a := x 1 2 4) (s 1 2 4))) (clash43 (h.2.2 2 4) p11))) (clash12 (h.2.2 3 0) p6) (clash32 (h.2.2 4 0) p9)) (clash34 (h.2.1 3 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 1 4) (s 3 1 4))) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 3 3) (fun p7 =>
      step (h.2.2 1 0) (clash10 (h.1 0 1) p3) (clash01 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (clash31 (h.2.1 3 0) p7) (miss (a := x 4 1 0) (s 4 1 0))) (clash13 (h.2.2 3 1) p6) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (fun p7 =>
      step (h.1 3 4) (fun p8 =>
      step (h.2.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 2 0) p4) (clash12 (h.2.2 3 0) p6) (clash32 (h.2.2 4 0) p8)) (clash34 (h.2.1 3 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case783_partition : ∀ i j k, case783_red i j k + case783_blue i j k = 1 := by decide


def case783_twice (i j k : Fin 5) : ℕ :=
  (([1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case783_degree_two : Lines case783_twice 2 ∧ (∀ i j k, case783_twice i j k ≤ 2 * case783_blue i j k) ∧ (∀ i j k, case783_twice i j k = 2 ↔ i = 1 ∧ j = 4 ∧ k = 2) := by unfold Lines; decide

-- Class data row 1249 (excluding the header)
def case1249_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1249_regular_red : Lines case1249_red 2 := by unfold Lines; decide

theorem case1249_no_red : ¬ ContainsLatin case1249_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 2 1) (fun p3 =>
      step (h.1 2 2) (clash12 (h.2.1 2 0) p3) (fun p4 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash24 (h.2.2 2 1) p4) (clash04 (h.2.2 2 2) p1) (miss (a := x 4 2 3) (s 4 2 3)) (miss (a := x 4 2 4) (s 4 2 4))) (miss (a := x 2 2 2) (s 2 2 2)) (miss (a := x 2 2 3) (s 2 2 3)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash02 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (fun p3 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash03 (h.2.1 1 2) p3) (fun p4 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p5 =>
      step (h.1 1 4) (fun p6 =>
      step (h.1 0 4) (clash10 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 0 3) (fun p8 =>
      step (h.1 1 2) (clash42 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash03 (h.2.2 2 3) p2) (clash13 (h.2.2 2 4) p9))) (clash43 (h.2.1 0 1) p7) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (clash14 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (miss (a := x 1 1 2) (s 1 1 2)) (clash31 (h.2.1 1 3) p4) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case1249_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1249_regular_blue : Lines case1249_blue 3 := by unfold Lines; decide

theorem case1249_no_blue : ¬ ContainsLatin case1249_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 1 3) (clash13 (h.1 1 0) p5) (miss (a := x 1 1 3) (s 1 1 3)) (fun p6 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (fun p7 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash21 (h.2.1 2 2) p7) (fun p8 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash10 (h.2.1 2 3) p8) (fun p9 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash14 (h.2.2 0 1) p5) (fun p10 =>
      step (h.2.1 3 2) (clash43 (h.2.2 0 2) p10) (miss (a := x 3 1 2) (s 3 1 2)) (clash23 (h.2.2 2 2) p7) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 4 0 3) (s 4 0 3)) (clash24 (h.2.2 0 4) p9))) (miss (a := x 2 1 4) (s 2 1 4))) (clash12 (h.2.2 2 3) p6) (clash02 (h.2.2 2 4) p2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 4 3) p4)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p6 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p7 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (fun p8 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (fun p9 =>
      step (h.1 4 3) (fun p10 =>
      step (h.1 2 3) (clash42 (h.2.2 3 0) p10) (fun p11 =>
      step (h.1 1 3) (clash41 (h.2.2 3 0) p10) (clash21 (h.2.2 3 1) p11) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p12 =>
      step (h.2.2 4 4) (clash24 (h.2.1 0 4) p2) (clash34 (h.2.1 1 4) p12) (clash04 (h.2.1 2 4) p6) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash03 (h.2.1 4 1) p8) (miss (a := x 4 3 2) (s 4 3 2)) (clash34 (h.2.2 3 3) p9) (miss (a := x 4 3 4) (s 4 3 4))) (clash03 (h.2.2 4 3) p4)) (clash34 (h.2.2 0 2) p7) (miss (a := x 4 0 3) (s 4 0 3)) (clash24 (h.2.2 0 4) p6)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.2 2 1) (clash12 (h.2.1 0 1) p1) (clash02 (h.2.1 1 1) p5) (miss (a := x 2 2 1) (s 2 2 1)) (fun p6 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 2 2 0) (s 2 2 0)) (clash10 (h.1 3 2) p6) (fun p7 =>
      step (h.1 4 3) (clash23 (h.2.1 4 0) p7) (fun p8 =>
      step (h.1 4 4) (clash24 (h.2.1 4 0) p7) (clash34 (h.2.1 4 1) p8) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4)))) (miss (a := x 4 2 1) (s 4 2 1))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p8 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.1 3 2) p8) (clash03 (h.2.2 3 3) p3) (fun p9 =>
      step (h.1 3 1) (fun p10 =>
      step (h.1 1 1) (clash31 (h.2.2 1 0) p10) (miss (a := x 1 1 1) (s 1 1 1)) (fun p11 =>
      step (h.2.1 4 2) (clash34 (h.2.2 0 2) p8) (clash14 (h.2.2 1 2) p11) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 1 1 3) (s 1 1 3)) (clash41 (h.2.1 1 4) p6)) (clash03 (h.2.2 1 1) p1) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (clash31 (h.2.1 3 4) p9))) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p7)))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 3 2) (fun p8 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p8) (fun p9 =>
      step (h.1 2 4) (fun p10 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p10) (fun p11 =>
      step (h.2.1 4 1) (clash14 (h.2.2 0 1) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash24 (h.2.2 3 1) p11) (clash34 (h.2.2 4 1) p9)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash32 (h.2.2 4 1) p9) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p7) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 2 1) p2) (clash13 (h.2.2 2 2) p6) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash01 (h.2.2 4 4) p4)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.2.1 2 3) (fun p8 =>
      step (h.2.1 2 4) (clash34 (h.1 2 0) p8) (miss (a := x 2 1 4) (s 2 1 4)) (fun p9 =>
      step (h.1 4 2) (fun p10 =>
      step (h.1 3 2) (clash43 (h.2.2 2 0) p10) (clash03 (h.2.2 2 1) p2) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 3 2) p11) (clash23 (h.2.2 0 3) p8) (fun p12 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (fun p13 =>
      step (h.2.1 4 3) (miss (a := x 4 0 3) (s 4 0 3)) (clash04 (h.2.2 1 3) p1) (clash14 (h.2.2 2 3) p6) (clash34 (h.2.2 3 3) p13) (miss (a := x 4 4 3) (s 4 4 3))) (clash03 (h.2.1 3 4) p12))) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (clash14 (h.2.2 2 3) p6) (clash24 (h.2.2 2 4) p9)) (miss (a := x 2 3 4) (s 2 3 4)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 1 3) p1) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 4 3) (s 2 4 3))) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p6) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.2.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.2 3 0) p6) (fun p7 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p7) (fun p8 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p7) (clash43 (h.2.2 4 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash31 (h.2.2 4 3) p9) (fun p10 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (miss (a := x 1 1 1) (s 1 1 1)) (fun p11 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash12 (h.2.1 1 2) p11) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p13 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash23 (h.2.2 1 1) p13) (clash03 (h.2.2 2 1) p2) (miss (a := x 3 3 1) (s 3 3 1)) (clash43 (h.2.2 4 1) p8)) (clash12 (h.2.2 1 2) p11) (clash02 (h.2.2 1 3) p1) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (clash41 (h.2.1 1 4) p10))) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p7 =>
      step (h.1 1 1) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p8) (fun p9 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p6) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p12 =>
      step (h.1 3 2) (fun p13 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.1 3 2) p12) (fun p14 =>
      step (h.2.1 4 3) (miss (a := x 4 0 3) (s 4 0 3)) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 2 3) p11) (clash34 (h.2.2 3 3) p14) (miss (a := x 4 4 3) (s 4 4 3))) (clash03 (h.2.2 3 4) p3)) (clash03 (h.2.2 2 1) p2) (clash13 (h.2.2 2 2) p6) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p10)) (clash02 (h.2.1 2 4) p10))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (clash41 (h.2.1 1 4) p7))) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 3) (clash03 (h.1 1 0) p5) (miss (a := x 1 1 3) (s 1 1 3)) (fun p6 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (fun p7 =>
      step (h.1 4 2) (fun p8 =>
      step (h.1 3 2) (clash43 (h.2.2 2 0) p8) (fun p9 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p1) (clash21 (h.2.1 3 1) p9) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (fun p10 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p11) (clash01 (h.2.2 4 3) p4) (fun p12 =>
      step (h.2.2 3 4) (clash23 (h.2.1 0 4) p2) (clash43 (h.2.1 1 4) p12) (miss (a := x 2 3 4) (s 2 3 4)) (clash13 (h.2.1 3 4) p10) (miss (a := x 4 3 4) (s 4 3 4)))) (miss (a := x 1 1 3) (s 1 1 3)) (clash31 (h.2.2 1 4) p10))) (clash23 (h.2.2 2 2) p7) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (clash14 (h.2.2 2 3) p6) (clash04 (h.2.2 2 4) p2)) (clash12 (h.2.2 2 3) p6) (clash02 (h.2.2 2 4) p2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 4 3) p4)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.2.1 1 0) (clash30 (h.1 1 0) p5) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (fun p7 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p6) (clash24 (h.2.2 3 1) p7) (miss (a := x 4 3 2) (s 4 3 2)) (fun p8 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (clash43 (h.2.2 3 3) p8) (clash03 (h.2.2 4 3) p4)) (miss (a := x 4 3 4) (s 4 3 4))) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 4 0) (s 1 4 0))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.2.1 4 2) (fun p7 =>
      step (h.2.1 4 4) (clash24 (h.1 4 0) p7) (fun p8 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p1) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash32 (h.2.2 1 1) p9) (clash12 (h.2.2 1 2) p6) (fun p10 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash10 (h.2.1 2 3) p10) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash43 (h.2.2 0 2) p7) (fun p13 =>
      step (h.1 3 2) (fun p14 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p14) (clash14 (h.2.1 3 1) p9) (miss (a := x 3 4 2) (s 3 4 2)) (clash04 (h.2.1 3 3) p13) (miss (a := x 3 4 4) (s 3 4 4))) (clash12 (h.2.1 3 1) p9) (clash23 (h.2.2 2 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash23 (h.2.2 0 4) p11)) (clash12 (h.2.1 2 3) p10) (clash02 (h.2.2 2 4) p2))) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p8)) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4))) (clash14 (h.2.2 1 2) p6) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 1 1 3) (s 1 1 3)) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p7) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p9) (fun p10 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p10) (fun p11 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p11) (clash14 (h.2.2 1 4) p6) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash02 (h.2.2 2 4) p2)) (clash42 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash14 (h.2.1 1 4) p6)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash13 (h.2.1 1 4) p6))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p9) (fun p10 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p9) (clash42 (h.2.2 3 1) p10) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p11) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p14) (clash34 (h.2.1 4 1) p10) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash14 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (clash12 (h.2.2 1 2) p7) (clash21 (h.2.1 2 3) p12) (miss (a := x 2 1 4) (s 2 1 4))) (clash02 (h.2.2 2 4) p2)) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (clash23 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p6)) (clash12 (h.2.1 1 2) p7) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (clash41 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.2 1 0) (clash30 (h.1 0 1) p1) (clash01 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (fun p6 =>
      step (h.2.2 1 1) (clash01 (h.2.1 0 1) p0) (miss (a := x 1 1 1) (s 1 1 1)) (fun p7 =>
      step (h.1 2 3) (fun p8 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p8) (clash14 (h.2.1 2 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash13 (h.2.1 2 1) p7) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.1 3 1) p6) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 4 1 0) (s 4 1 0))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p7 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (clash13 (h.2.2 2 1) p7) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 3 2) p8) (clash13 (h.2.2 0 3) p5) (fun p9 =>
      step (h.1 2 0) (fun p10 =>
      step (h.1 2 3) (clash03 (h.2.1 2 0) p10) (fun p11 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p10) (clash34 (h.2.1 2 1) p11) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (clash32 (h.2.2 0 4) p9))) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash42 (h.2.1 1 2) p6) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.2.1 4 1) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 3 1) p6) (fun p7 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (fun p8 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash23 (h.2.2 1 1) p8) (fun p9 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p2) (fun p10 =>
      step (h.1 2 3) (clash42 (h.2.2 3 0) p10) (clash12 (h.2.2 3 1) p6) (fun p11 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 3 2) p11) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.2.1 2 0) (clash12 (h.2.2 0 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.2 3 0) p10) (clash32 (h.2.2 4 0) p13)) (clash43 (h.2.2 4 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash34 (h.2.1 3 3) p12) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 3 4) p3)) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash10 (h.1 4 4) p7)) (miss (a := x 3 3 1) (s 3 3 1)) (clash43 (h.2.2 4 1) p7)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 3 1) p6) (clash42 (h.2.2 4 1) p7))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (clash02 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p7) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 0 1) p0) (fun p9 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash01 (h.2.1 4 2) p9) (clash04 (h.2.2 1 3) p1) (clash21 (h.2.1 4 4) p8)) (miss (a := x 4 0 3) (s 4 0 3)) (clash20 (h.2.1 4 4) p8))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 4 3) (s 2 4 3)))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash12 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (fun p5 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p3) (fun p6 =>
      step (h.2.2 3 4) (clash34 (h.1 0 3) p1) (clash13 (h.2.1 1 4) p5) (miss (a := x 2 3 4) (s 2 3 4)) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p8 =>
      step (h.1 3 4) (fun p9 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p9) (fun p10 =>
      step (h.1 3 2) (clash42 (h.2.1 3 0) p9) (clash03 (h.2.2 2 1) p4) (fun p11 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash31 (h.2.2 2 2) p11) (fun p12 =>
      step (h.2.2 4 3) (clash34 (h.2.1 0 3) p1) (clash24 (h.2.1 1 3) p12) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 3 3) p8) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash14 (h.2.1 3 1) p6) (miss (a := x 3 4 2) (s 3 4 2)) (clash04 (h.2.1 3 3) p8) (miss (a := x 3 4 4) (s 3 4 4))) (clash30 (h.2.1 3 4) p7)) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (clash13 (h.2.2 1 4) p5))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p5 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (fun p6 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (clash42 (h.2.2 1 2) p6) (fun p7 =>
      step (h.2.1 4 3) (miss (a := x 4 0 3) (s 4 0 3)) (clash23 (h.1 4 1) p6) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (clash13 (h.2.2 2 1) p9) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.2 2 2) p10) (clash12 (h.2.1 2 3) p7) (fun p11 =>
      step (h.1 2 0) (fun p12 =>
      step (h.1 1 0) (clash21 (h.2.2 0 0) p12) (clash20 (h.2.1 1 1) p9) (miss (a := x 1 0 2) (s 1 0 2)) (fun p13 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p12) (fun p14 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 1 1) p3) (clash13 (h.2.2 2 1) p9) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 4 1) p14)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash10 (h.2.1 2 3) p7) (clash20 (h.2.1 2 4) p11))) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash42 (h.2.1 1 2) p5) (clash41 (h.2.2 2 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 3 2) (s 4 3 2)) (clash14 (h.2.2 4 2) p5)) (fun p5 =>
      step (h.2.1 3 3) (fun p6 =>
      step (h.2.2 4 2) (clash04 (h.2.1 0 2) p0) (clash32 (h.1 1 4) p5) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 3 4 2) (s 3 4 2)) (fun p7 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p4) (fun p8 =>
      step (h.2.1 4 1) (fun p9 =>
      step (h.1 1 0) (fun p10 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p10) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p6) (fun p11 =>
      step (h.2.1 2 0) (clash12 (h.2.2 0 0) p10) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 2 0) (s 2 2 0)) (clash42 (h.2.2 3 0) p8) (fun p12 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p12) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (clash42 (h.2.1 3 1) p13) (fun p14 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p15 =>
      step (h.1 1 3) (clash41 (h.2.2 3 0) p8) (clash23 (h.2.1 1 1) p15) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p16 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.1 3 2) p14) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 3 4) p16))) (clash31 (h.2.2 2 2) p14) (clash42 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p5) (miss (a := x 3 4 4) (s 3 4 4))))) (clash41 (h.2.2 0 1) p9) (miss (a := x 1 0 2) (s 1 0 2)) (clash40 (h.2.1 1 3) p5) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash01 (h.1 4 3) p8) (clash21 (h.1 4 4) p7)) (clash20 (h.1 4 4) p7))) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 4 3) p5)) (clash01 (h.2.2 4 4) p2)) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash12 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (clash14 (h.2.2 1 2) p5) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 3 2) (s 4 3 2)) (fun p8 =>
      step (h.1 1 0) (fun p9 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p9) (fun p10 =>
      step (h.2.1 4 1) (fun p11 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p9) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p14) (clash12 (h.2.2 3 1) p10) (fun p15 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p15) (clash12 (h.2.2 2 3) p6) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (clash23 (h.2.2 0 3) p12) (fun p17 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p3) (clash23 (h.2.2 1 1) p13) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (clash01 (h.2.1 3 4) p17)))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash14 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (clash12 (h.2.2 1 2) p5) (clash01 (h.2.1 2 3) p12) (miss (a := x 2 1 4) (s 2 1 4))) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (fun p13 =>
      step (h.1 2 3) (fun p14 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p14) (fun p15 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash41 (h.2.1 2 1) p15) (clash12 (h.2.2 1 2) p5) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p17 =>
      step (h.1 3 2) (fun p18 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p18) (clash23 (h.2.2 4 1) p15) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 2 1) p4) (clash23 (h.2.2 2 2) p13) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash23 (h.2.2 0 4) p12)) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (clash12 (h.2.2 3 1) p10) (clash23 (h.2.1 2 2) p13) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 3) p6) (clash02 (h.2.1 2 4) p12))) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash14 (h.2.2 3 1) p10) (clash21 (h.1 4 4) p8)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p9 =>
      step (h.1 1 3) (fun p10 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash14 (h.2.2 0 1) p9) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 0 3) (s 4 0 3)) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p12 =>
      step (h.1 2 0) (fun p13 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p13) (fun p14 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash41 (h.2.1 2 1) p14) (clash12 (h.2.2 1 2) p5) (fun p15 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 1 2) p5) (clash24 (h.2.2 1 3) p15) (clash01 (h.2.1 4 4) p11)) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p12) (clash42 (h.2.2 0 4) p11)) (clash43 (h.2.2 0 4) p11))) (clash03 (h.2.1 1 1) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 0 2) (s 1 0 2)) (clash20 (h.2.1 1 3) p6) (miss (a := x 1 0 4) (s 1 0 4))))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash42 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p3) (fun p8 =>
      step (h.1 3 4) (fun p9 =>
      step (h.1 3 2) (clash42 (h.2.1 3 0) p9) (clash03 (h.2.2 2 1) p4) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.2 2 2) p10) (clash12 (h.2.2 2 3) p7) (fun p11 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p1) (clash14 (h.2.1 1 4) p5) (clash24 (h.2.1 2 4) p11) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash14 (h.2.1 3 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (clash13 (h.2.2 1 4) p5)) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 3) p2) (clash14 (h.2.1 1 4) p5))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 3) (fun p5 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p4) (clash14 (h.2.2 3 0) p5) (fun p6 =>
      step (h.1 3 4) (clash43 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 2 4) (clash42 (h.2.2 4 0) p6) (clash32 (h.2.2 4 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p9 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (clash41 (h.2.1 1 2) p9) (miss (a := x 1 1 3) (s 1 1 3)) (fun p10 =>
      step (h.1 3 1) (fun p11 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (clash42 (h.2.1 3 1) p7) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.2 2 2) p12) (fun p13 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p14 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p5) (clash20 (h.2.1 1 1) p14) (miss (a := x 1 0 2) (s 1 0 2)) (fun p15 =>
      step (h.1 2 0) (fun p16 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (fun p17 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (clash24 (h.2.2 1 2) p17) (miss (a := x 4 2 2) (s 4 2 2)) (miss (a := x 4 3 2) (s 4 3 2)) (clash02 (h.1 4 4) p6)) (clash21 (h.2.1 2 3) p13) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p13) (clash40 (h.2.1 2 4) p8)) (miss (a := x 1 0 4) (s 1 0 4))) (clash42 (h.2.1 1 2) p9) (clash21 (h.2.2 2 3) p13) (miss (a := x 1 2 4) (s 1 2 4))) (clash42 (h.2.1 2 4) p8)) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash03 (h.2.2 1 1) p3) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (clash13 (h.2.2 1 4) p10))) (clash01 (h.2.2 4 3) p2) (clash21 (h.2.2 4 4) p8))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4)))) (fun p5 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 3 1) p5) (fun p6 =>
      step (h.1 3 4) (fun p7 =>
      step (h.1 3 1) (clash41 (h.2.1 3 0) p7) (clash03 (h.2.2 1 1) p3) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 1 3) (s 3 1 3)) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p9 =>
      step (h.1 1 0) (fun p10 =>
      step (h.2.2 1 0) (clash10 (h.1 0 1) p3) (clash01 (h.2.1 1 0) p10) (miss (a := x 2 1 0) (s 2 1 0)) (clash41 (h.2.1 3 0) p7) (miss (a := x 4 1 0) (s 4 1 0))) (clash30 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (clash31 (h.2.2 0 3) p9) (miss (a := x 1 0 4) (s 1 0 4))) (clash10 (h.2.1 3 4) p8))) (clash23 (h.2.2 4 1) p6) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4)))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case1249_partition : ∀ i j k, case1249_red i j k + case1249_blue i j k = 1 := by decide


def case1249_twice (i j k : Fin 5) : ℕ :=
  (([0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1249_degree_two : Lines case1249_twice 2 ∧ (∀ i j k, case1249_twice i j k ≤ 2 * case1249_blue i j k) ∧ (∀ i j k, case1249_twice i j k = 2 ↔ i = 4 ∧ j = 0 ∧ k = 4) := by unfold Lines; decide

-- Class data row 1271 (excluding the header)
def case1271_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1271_regular_red : Lines case1271_red 2 := by unfold Lines; decide

theorem case1271_no_red : ¬ ContainsLatin case1271_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p3 =>
      step (h.1 2 4) (miss (a := x 2 4 0) (s 2 4 0)) (miss (a := x 2 4 1) (s 2 4 1)) (clash14 (h.2.1 2 2) p3) (fun p4 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (miss (a := x 2 3 1) (s 2 3 1)) (miss (a := x 2 3 2) (s 2 3 2)) (clash43 (h.2.1 2 3) p4) (fun p5 =>
      step (h.1 3 0) (fun p6 =>
      step (h.1 2 0) (clash32 (h.2.2 0 0) p6) (fun p7 =>
      step (h.1 2 2) (fun p8 =>
      step (h.1 1 2) (clash21 (h.2.2 2 0) p8) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.2.2 0 4) (clash34 (h.1 0 0) p0) (clash20 (h.2.1 1 4) p9) (miss (a := x 2 0 4) (s 2 0 4)) (miss (a := x 3 0 4) (s 3 0 4)) (miss (a := x 4 0 4) (s 4 0 4)))) (clash02 (h.2.1 2 1) p7) (miss (a := x 2 2 2) (s 2 2 2)) (miss (a := x 2 2 3) (s 2 2 3)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash03 (h.2.2 0 3) p0) (miss (a := x 3 0 4) (s 3 0 4)))) (miss (a := x 2 4 4) (s 2 4 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash02 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (miss (a := x 1 0 1) (s 1 0 1)) (fun p3 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash03 (h.2.1 1 2) p3) (fun p4 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p5 =>
      step (h.1 1 4) (fun p6 =>
      step (h.1 0 4) (clash10 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 0 3) (fun p8 =>
      step (h.1 1 2) (clash42 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 2 3) p2) (clash14 (h.2.2 2 4) p9))) (clash43 (h.2.1 0 1) p7) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (clash14 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (miss (a := x 1 1 2) (s 1 1 2)) (clash31 (h.2.1 1 3) p4) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case1271_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1271_regular_blue : Lines case1271_blue 3 := by unfold Lines; decide

theorem case1271_no_blue : ¬ ContainsLatin case1271_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 1 3) (clash13 (h.1 1 0) p5) (miss (a := x 1 1 3) (s 1 1 3)) (fun p6 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (fun p7 =>
      step (h.1 3 2) (fun p8 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p8) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (fun p9 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p8) (fun p10 =>
      step (h.1 4 2) (clash34 (h.2.2 2 0) p8) (fun p11 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash23 (h.2.1 4 1) p11) (miss (a := x 4 3 2) (s 4 3 2)) (clash34 (h.2.2 3 3) p9) (fun p12 =>
      step (h.1 1 3) (fun p13 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p13) (fun p14 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (fun p15 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash20 (h.2.1 2 2) p7) (clash42 (h.2.2 0 3) p15) (fun p16 =>
      step (h.1 2 4) (fun p17 =>
      step (h.2.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 1 0) (s 4 1 0)) (clash34 (h.2.2 2 0) p8) (miss (a := x 4 3 0) (s 4 3 0)) (clash24 (h.2.2 4 0) p17)) (clash32 (h.2.2 4 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p16))) (clash30 (h.2.1 4 4) p12)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash41 (h.2.2 3 4) p12))) (clash24 (h.2.2 2 2) p7) (miss (a := x 4 2 3) (s 4 2 3)) (miss (a := x 4 2 4) (s 4 2 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash13 (h.2.2 2 3) p6) (clash03 (h.2.2 2 4) p2)) (clash12 (h.2.2 2 3) p6) (clash02 (h.2.2 2 4) p2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 4 3) p4)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p5) (fun p6 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash02 (h.2.1 2 2) p7) (fun p8 =>
      step (h.1 2 1) (fun p9 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p9) (fun p10 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p9) (clash34 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p12 =>
      step (h.1 1 1) (clash21 (h.2.2 1 0) p9) (miss (a := x 1 1 1) (s 1 1 1)) (clash41 (h.2.1 1 2) p12) (miss (a := x 1 1 3) (s 1 1 3)) (fun p13 =>
      step (h.2.1 3 4) (clash43 (h.2.2 0 4) p6) (clash13 (h.2.2 1 4) p13) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4)))) (clash01 (h.2.2 4 3) p4) (clash21 (h.2.2 4 4) p11))) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash02 (h.2.2 1 1) p1) (miss (a := x 2 1 2) (s 2 1 2)) (clash21 (h.2.1 2 3) p8) (miss (a := x 2 1 4) (s 2 1 4))) (clash02 (h.2.2 2 4) p2)) (clash12 (h.2.2 0 3) p5) (clash42 (h.2.2 0 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.2.1 3 1) (clash13 (h.2.2 0 1) p5) (clash03 (h.2.2 1 1) p1) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 3 1) (s 3 3 1)) (fun p6 =>
      step (h.1 4 4) (fun p7 =>
      step (h.1 2 4) (clash42 (h.2.2 4 0) p7) (clash32 (h.2.2 4 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p9 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash02 (h.2.1 1 1) p5) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p10) (fun p11 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 2 3) p11) (clash03 (h.2.2 3 3) p3) (clash13 (h.1 3 4) p6)) (clash02 (h.2.2 2 4) p2)) (clash42 (h.2.1 1 3) p9) (miss (a := x 1 2 4) (s 1 2 4))) (clash21 (h.2.2 4 4) p8))) (clash34 (h.2.2 4 1) p6) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p5) (fun p7 =>
      step (h.2.1 2 4) (clash42 (h.2.2 0 4) p7) (miss (a := x 2 1 4) (s 2 1 4)) (clash02 (h.2.2 2 4) p2) (miss (a := x 2 3 4) (s 2 3 4)) (clash12 (h.2.2 4 4) p6)))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 4 2) (fun p8 =>
      step (h.2.1 2 2) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p5) (clash23 (h.2.2 0 2) p9) (miss (a := x 3 0 3) (s 3 0 3)) (fun p10 =>
      step (h.1 3 2) (clash43 (h.2.2 2 0) p8) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (fun p11 =>
      step (h.2.1 2 3) (clash23 (h.1 2 0) p9) (clash02 (h.2.2 1 3) p1) (clash32 (h.2.2 2 3) p11) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 4 3) (s 2 4 3))) (clash02 (h.2.1 3 4) p10))) (miss (a := x 2 1 2) (s 2 1 2)) (clash12 (h.2.2 2 2) p6) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 4 2) (s 2 4 2))) (clash04 (h.2.2 2 1) p2) (clash14 (h.2.2 2 2) p6) (miss (a := x 4 2 3) (s 4 2 3)) (miss (a := x 4 2 4) (s 4 2 4))) (clash01 (h.2.2 4 4) p4)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.2.1 2 3) (fun p8 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 0 3) p8) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p5) (fun p10 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (fun p11 =>
      step (h.1 4 2) (fun p12 =>
      step (h.1 3 2) (clash43 (h.2.2 2 0) p12) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash13 (h.2.2 2 3) p6) (fun p13 =>
      step (h.2.1 2 4) (clash34 (h.1 2 0) p8) (miss (a := x 2 1 4) (s 2 1 4)) (clash32 (h.2.2 2 4) p13) (miss (a := x 2 3 4) (s 2 3 4)) (clash02 (h.2.2 4 4) p4))) (clash04 (h.2.2 2 1) p2) (clash12 (h.2.1 4 2) p11) (miss (a := x 4 2 3) (s 4 2 3)) (miss (a := x 4 2 4) (s 4 2 4))) (clash04 (h.2.2 1 3) p1) (clash01 (h.2.1 4 4) p9)) (miss (a := x 3 0 3) (s 3 0 3)) (clash43 (h.2.2 0 4) p9))) (clash02 (h.2.2 1 3) p1) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 4 3) (s 2 4 3))) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p6) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash31 (h.2.1 1 0) p6) (fun p7 =>
      step (h.2.2 1 1) (clash31 (h.1 0 1) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.1 2 1) p7) (fun p8 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (miss (a := x 1 1 1) (s 1 1 1)) (fun p9 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash12 (h.2.1 1 2) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p10) (fun p11 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p7) (fun p12 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (clash43 (h.2.1 2 1) p12) (fun p13 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p13) (clash12 (h.2.2 2 3) p10) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash30 (h.2.1 2 2) p13) (fun p15 =>
      step (h.1 3 2) (fun p16 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 3 2) p13) (fun p17 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p16) (clash14 (h.2.1 3 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (clash34 (h.2.1 3 3) p17) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash13 (h.2.2 2 3) p10) (clash23 (h.2.2 2 4) p14)) (clash20 (h.2.1 2 4) p14))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p11))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p11 =>
      step (h.1 3 4) (fun p12 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (fun p13 =>
      step (h.1 4 2) (fun p14 =>
      step (h.1 4 4) (clash34 (h.2.2 4 0) p12) (fun p15 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p7) (clash42 (h.2.2 4 1) p15) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p16 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p11) (fun p17 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p18 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (fun p19 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p5) (clash23 (h.2.2 0 2) p18) (miss (a := x 3 0 3) (s 3 0 3)) (fun p20 =>
      step (h.1 3 2) (clash42 (h.2.1 3 0) p12) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash23 (h.2.2 2 3) p17) (clash02 (h.2.1 3 4) p20))) (clash03 (h.2.1 2 2) p18) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash20 (h.2.1 2 3) p17) (clash40 (h.2.1 2 4) p16)) (clash42 (h.2.1 2 4) p16))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash04 (h.2.2 2 1) p2) (clash14 (h.2.2 2 2) p11) (miss (a := x 4 2 3) (s 4 2 3)) (miss (a := x 4 2 4) (s 4 2 4))) (clash04 (h.2.2 1 3) p1) (clash14 (h.2.2 1 4) p9)) (clash14 (h.2.1 3 1) p8) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p10) (miss (a := x 3 4 4) (s 3 4 4))) (clash42 (h.2.1 1 3) p10) (miss (a := x 1 2 4) (s 1 2 4))) (clash14 (h.2.1 1 4) p9))) (miss (a := x 4 1 1) (s 4 1 1))) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 4 1 0) (s 4 1 0))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p7 =>
      step (h.1 1 1) (fun p8 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p8) (fun p9 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p8) (fun p10 =>
      step (h.1 2 4) (fun p11 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p11) (clash12 (h.2.2 3 1) p9) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash30 (h.2.1 2 2) p12) (clash12 (h.2.2 0 3) p5) (fun p13 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p5) (clash24 (h.2.2 0 4) p13))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash14 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (clash41 (h.2.1 1 4) p7))) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 3) (clash03 (h.1 1 0) p5) (miss (a := x 1 1 3) (s 1 1 3)) (fun p6 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (fun p7 =>
      step (h.1 3 2) (fun p8 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p8) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (fun p9 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p8) (fun p10 =>
      step (h.1 4 2) (clash34 (h.2.2 2 0) p8) (fun p11 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash23 (h.2.1 4 1) p11) (miss (a := x 4 3 2) (s 4 3 2)) (clash34 (h.2.2 3 3) p9) (fun p12 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p13 =>
      step (h.1 2 3) (fun p14 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p14) (clash32 (h.2.2 4 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p15 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p16 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash41 (h.2.1 1 2) p16) (miss (a := x 1 1 3) (s 1 1 3)) (fun p17 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash20 (h.2.1 2 2) p7) (fun p18 =>
      step (h.1 4 0) (clash14 (h.2.2 0 0) p5) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 0 3) p18) (clash30 (h.2.1 4 4) p12)) (clash40 (h.2.1 2 4) p15))) (clash01 (h.2.2 4 3) p4) (clash21 (h.2.2 4 4) p15))) (clash12 (h.2.2 3 1) p13) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash41 (h.2.2 3 4) p12))) (clash24 (h.2.2 2 2) p7) (miss (a := x 4 2 3) (s 4 2 3)) (miss (a := x 4 2 4) (s 4 2 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash13 (h.2.2 2 3) p6) (clash03 (h.2.2 2 4) p2)) (clash12 (h.2.2 2 3) p6) (clash02 (h.2.2 2 4) p2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 4 3) p4)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.2.1 1 0) (clash30 (h.1 1 0) p5) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (fun p7 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (clash31 (h.2.1 2 1) p7) (miss (a := x 2 1 2) (s 2 1 2)) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (fun p9 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash20 (h.2.1 2 2) p9) (clash12 (h.2.2 0 3) p5) (fun p11 =>
      step (h.1 2 4) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (fun p13 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (fun p14 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash24 (h.2.2 1 3) p8) (miss (a := x 4 2 3) (s 4 2 3)) (clash34 (h.2.2 3 3) p14) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 0 3) (s 3 0 3)) (clash23 (h.2.2 0 4) p11)) (clash34 (h.2.1 2 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p11))) (clash21 (h.2.2 2 2) p9) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (clash12 (h.2.1 2 3) p8) (clash02 (h.2.2 2 4) p2)) (miss (a := x 2 1 4) (s 2 1 4))) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 4 0) (s 1 4 0))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 1 2) p6) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash42 (h.2.2 2 2) p7) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p9 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash23 (h.2.1 1 1) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p11 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 2 3) p8) (clash03 (h.2.2 3 3) p3) (clash13 (h.2.2 4 3) p11)) (clash34 (h.2.1 1 4) p10))) (clash12 (h.2.1 1 2) p6) (clash21 (h.2.2 2 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash02 (h.2.2 2 4) p2)) (miss (a := x 4 3 2) (s 4 3 2)) (clash04 (h.2.2 4 2) p4)) (miss (a := x 1 1 3) (s 1 1 3)) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p7) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p9) (fun p10 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 2 3) p10) (clash03 (h.2.2 3 3) p3) (clash13 (h.2.2 4 3) p8)) (clash02 (h.2.2 2 4) p2)) (clash42 (h.2.1 1 3) p8) (miss (a := x 1 2 4) (s 1 2 4))) (clash14 (h.2.1 1 4) p6)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash13 (h.2.1 1 4) p6))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p9) (miss (a := x 3 3 1) (s 3 3 1)) (fun p10 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p9) (fun p11 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (clash31 (h.2.1 2 1) p11) (miss (a := x 2 1 2) (s 2 1 2)) (fun p12 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash24 (h.2.2 1 3) p12) (miss (a := x 4 2 3) (s 4 2 3)) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 2 1 4) (s 2 1 4))) (clash32 (h.2.2 3 2) p10) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash03 (h.2.2 3 3) p3) (miss (a := x 3 3 4) (s 3 3 4))) (clash23 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p6)) (clash12 (h.2.1 1 2) p7) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (clash41 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 4 0) (clash14 (h.2.2 0 0) p5) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 2 0) p2) (miss (a := x 4 3 0) (s 4 3 0)) (fun p6 =>
      step (h.1 2 4) (clash42 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 2 1) (fun p8 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p8) (clash43 (h.2.1 2 1) p7) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash41 (h.2.1 2 1) p7) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p7 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (clash14 (h.2.2 2 1) p7) (fun p8 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash21 (h.2.1 4 2) p8) (clash04 (h.2.2 1 3) p1) (fun p9 =>
      step (h.1 1 1) (fun p10 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p10) (clash23 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p10) (fun p12 =>
      step (h.1 2 3) (fun p13 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p13) (clash14 (h.2.1 2 1) p12) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash13 (h.2.1 2 1) p12) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (miss (a := x 2 1 4) (s 2 1 4)))) (miss (a := x 1 1 1) (s 1 1 1)) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (clash41 (h.2.2 1 4) p9))) (miss (a := x 4 2 3) (s 4 2 3)) (miss (a := x 4 2 4) (s 4 2 4))) (clash42 (h.2.1 1 2) p6) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p6) (miss (a := x 4 3 2) (s 4 3 2)) (fun p7 =>
      step (h.1 4 0) (clash14 (h.2.2 0 0) p5) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash30 (h.2.1 4 3) p7) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash32 (h.2.2 0 2) p9) (fun p10 =>
      step (h.1 3 3) (fun p11 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p11) (clash12 (h.2.2 3 1) p6) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p12) (clash02 (h.2.1 2 3) p10) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (fun p14 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p6) (fun p15 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p15) (miss (a := x 1 1 3) (s 1 1 3)) (fun p16 =>
      step (h.2.1 3 4) (clash43 (h.2.2 0 4) p8) (clash13 (h.2.2 1 4) p16) (clash23 (h.2.2 2 4) p13) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4)))) (clash31 (h.2.2 2 3) p14) (miss (a := x 1 2 4) (s 1 2 4))) (clash23 (h.2.2 2 4) p13))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.1 3 2) p9) (clash43 (h.2.2 3 3) p7) (miss (a := x 3 3 4) (s 3 3 4))) (clash42 (h.2.2 0 4) p8)) (miss (a := x 3 0 3) (s 3 0 3)) (clash43 (h.2.2 0 4) p8))) (clash04 (h.2.2 3 4) p3)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (clash02 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash23 (h.2.2 2 3) p7) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash32 (h.2.2 0 2) p9) (clash12 (h.2.2 0 3) p5) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p11 =>
      step (h.1 2 1) (fun p12 =>
      step (h.1 1 1) (clash21 (h.2.2 1 0) p12) (miss (a := x 1 1 1) (s 1 1 1)) (fun p13 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p14 =>
      step (h.1 1 3) (fun p15 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p12) (fun p16 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p12) (clash43 (h.2.1 2 1) p16) (fun p17 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p15) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.1 3 2) p9) (fun p18 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash04 (h.2.2 1 3) p1) (miss (a := x 4 2 3) (s 4 2 3)) (clash34 (h.2.2 3 3) p18) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (clash23 (h.2.1 1 1) p14) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash12 (h.2.1 1 2) p13) (clash02 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (clash41 (h.2.1 1 4) p6)) (clash32 (h.2.2 1 1) p11) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (miss (a := x 2 1 4) (s 2 1 4))) (clash01 (h.2.1 3 2) p9) (miss (a := x 3 1 3) (s 3 1 3)) (clash21 (h.2.1 3 4) p8))) (miss (a := x 3 0 3) (s 3 0 3)) (clash20 (h.2.1 3 4) p8))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 4 3) (s 2 4 3)))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash12 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (fun p5 =>
      step (h.2.2 3 4) (clash34 (h.1 0 3) p1) (clash13 (h.2.1 1 4) p5) (miss (a := x 2 3 4) (s 2 3 4)) (miss (a := x 3 3 4) (s 3 3 4)) (fun p6 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p4) (clash41 (h.1 4 3) p6) (fun p7 =>
      step (h.1 2 4) (fun p8 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p8) (clash43 (h.2.2 4 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash42 (h.2.1 1 2) p10) (fun p11 =>
      step (h.1 1 0) (fun p12 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p12) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p8) (clash12 (h.2.2 3 1) p13) (fun p14 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p14) (clash12 (h.2.2 2 3) p11) (fun p15 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p16 =>
      step (h.1 4 0) (clash14 (h.2.2 0 0) p12) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 0 3) p16) (clash30 (h.2.1 4 4) p6)) (clash20 (h.2.1 2 4) p15))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash13 (h.2.1 1 4) p5)) (fun p12 =>
      step (h.1 1 3) (fun p13 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p12) (clash03 (h.2.2 0 2) p0) (miss (a := x 3 0 3) (s 3 0 3)) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p15 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (fun p16 =>
      step (h.2.1 3 1) (clash13 (h.2.2 0 1) p12) (clash23 (h.2.2 1 1) p16) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 3 1) (s 3 3 1)) (clash43 (h.2.2 4 1) p7)) (miss (a := x 2 1 2) (s 2 1 2)) (clash01 (h.2.1 2 3) p15) (miss (a := x 2 1 4) (s 2 1 4))) (clash32 (h.2.2 0 4) p14))) (clash03 (h.2.1 1 1) p12) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash13 (h.2.1 1 4) p5)) (miss (a := x 1 0 2) (s 1 0 2)) (clash20 (h.2.1 1 3) p11) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 1 2 4) (s 1 2 4))) (clash31 (h.2.2 4 3) p9) (clash01 (h.2.2 4 4) p2)) (miss (a := x 3 4 4) (s 3 4 4))) (clash42 (h.2.2 4 1) p7) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2))))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p5 =>
      step (h.2.2 4 3) (clash34 (h.2.1 0 3) p1) (clash23 (h.1 1 4) p5) (miss (a := x 2 4 3) (s 2 4 3)) (fun p6 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash42 (h.2.1 3 3) p6) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p8 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (fun p9 =>
      step (h.1 3 3) (fun p10 =>
      step (h.2.1 2 4) (fun p11 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash34 (h.2.2 1 2) p9) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash42 (h.2.2 2 2) p12) (fun p13 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p14 =>
      step (h.1 1 3) (clash31 (h.2.2 3 0) p10) (clash23 (h.2.1 1 1) p14) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p15 =>
      step (h.1 1 1) (fun p16 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p16) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (clash21 (h.2.1 2 3) p13) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 1 1 1) (s 1 1 1)) (clash41 (h.2.1 1 2) p5) (miss (a := x 1 1 3) (s 1 1 3)) (clash31 (h.2.1 1 4) p15))) (clash42 (h.2.1 1 2) p5) (clash21 (h.2.2 2 3) p13) (miss (a := x 1 2 4) (s 1 2 4))) (clash32 (h.2.2 2 4) p7)) (miss (a := x 4 3 2) (s 4 3 2)) (clash14 (h.2.2 4 2) p5)) (miss (a := x 2 1 4) (s 2 1 4)) (clash32 (h.2.2 2 4) p7) (miss (a := x 2 3 4) (s 2 3 4)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 3 1) (s 3 3 1)) (clash13 (h.2.1 3 2) p9) (clash03 (h.2.2 3 3) p1) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash21 (h.2.1 3 4) p7)) (clash03 (h.2.2 0 2) p0) (miss (a := x 3 0 3) (s 3 0 3)) (clash20 (h.2.1 3 4) p7))) (miss (a := x 4 4 3) (s 4 4 3))) (fun p5 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (fun p6 =>
      step (h.2.2 2 4) (clash42 (h.2.1 0 4) p2) (miss (a := x 1 2 4) (s 1 2 4)) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p8 =>
      step (h.1 2 1) (fun p9 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p9) (fun p10 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p9) (clash43 (h.2.1 2 1) p10) (fun p11 =>
      step (h.1 3 3) (fun p12 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p12) (clash23 (h.2.2 4 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p5) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.2 3 2) p11) (clash03 (h.2.2 3 3) p1) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (clash01 (h.2.1 2 3) p8) (miss (a := x 2 1 4) (s 2 1 4))) (clash20 (h.2.1 2 4) p7)) (clash34 (h.1 3 2) p6) (miss (a := x 4 2 4) (s 4 2 4))) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 4 3) p5)) (clash01 (h.2.2 4 4) p2)) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash12 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.2.1 3 2) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 2 2) (s 3 2 2)) (fun p8 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash13 (h.2.2 2 3) p6) (clash23 (h.1 3 3) p8) (clash03 (h.2.2 4 3) p2)) (miss (a := x 3 4 2) (s 3 4 2)))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 3) (s 1 1 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash42 (h.2.1 1 2) p6) (fun p7 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash13 (h.2.2 2 3) p7) (fun p8 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (fun p9 =>
      step (h.1 1 3) (fun p10 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p10) (fun p11 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p10) (clash42 (h.2.2 3 1) p9) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p12) (clash12 (h.2.2 2 3) p7) (fun p13 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p1) (clash14 (h.2.1 1 4) p5) (clash24 (h.2.1 2 4) p13) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 0 2) (s 1 0 2)) (clash20 (h.2.1 1 3) p7) (miss (a := x 1 0 4) (s 1 0 4))) (clash41 (h.2.2 3 1) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 4 3 2) (s 4 3 2)) (clash34 (h.2.2 3 3) p8) (clash04 (h.2.2 3 4) p1)) (clash03 (h.2.2 4 3) p2)) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 3) p2) (clash14 (h.2.1 1 4) p5))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 3) (fun p5 =>
      step (h.2.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 2 0) p4) (clash13 (h.2.2 3 0) p5) (fun p6 =>
      step (h.2.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p7 =>
      step (h.2.1 3 1) (fun p8 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p5) (clash31 (h.2.2 0 1) p8) (miss (a := x 1 0 2) (s 1 0 2)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p9) (fun p10 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p6) (fun p11 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p5) (clash43 (h.2.1 2 1) p11) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p12) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (clash23 (h.2.2 2 3) p13) (fun p14 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (fun p15 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (clash31 (h.2.2 1 2) p15) (miss (a := x 1 1 3) (s 1 1 3)) (fun p16 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p10) (clash14 (h.2.2 1 4) p16) (miss (a := x 4 2 4) (s 4 2 4)) (clash04 (h.2.2 3 4) p1) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 3 1 3) (s 3 1 3)) (clash21 (h.2.1 3 4) p14))) (clash02 (h.2.1 2 4) p10)) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p10))) (miss (a := x 1 0 4) (s 1 0 4))) (clash03 (h.2.2 1 1) p3) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 3 1) (s 3 3 1)) (clash01 (h.1 3 4) p6)) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.2 3 0) p5) (clash32 (h.2.2 4 0) p6))) (fun p5 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p5) (miss (a := x 4 3 2) (s 4 3 2)) (fun p6 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 3 1) p5) (fun p7 =>
      step (h.1 3 4) (fun p8 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p8) (miss (a := x 3 3 1) (s 3 3 1)) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.1 2 1) (clash31 (h.2.1 2 0) p10) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash10 (h.2.1 2 3) p11) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 2 2 1) (s 2 2 1)) (fun p13 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p5) (clash21 (h.2.2 2 2) p13) (fun p14 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash13 (h.2.2 2 3) p14) (clash43 (h.2.2 3 3) p6) (clash03 (h.2.2 4 3) p2)) (miss (a := x 1 2 4) (s 1 2 4))) (clash12 (h.2.1 2 3) p11) (clash02 (h.2.1 2 4) p12))) (miss (a := x 2 1 4) (s 2 1 4))) (clash12 (h.2.2 3 1) p5) (clash32 (h.2.2 3 2) p9) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash43 (h.2.2 3 3) p6) (miss (a := x 3 3 4) (s 3 3 4))) (clash23 (h.2.2 4 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4)))) (clash04 (h.2.2 3 4) p1)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case1271_partition : ∀ i j k, case1271_red i j k + case1271_blue i j k = 1 := by decide


def case1271_twice (i j k : Fin 5) : ℕ :=
  (([0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1271_degree_two : Lines case1271_twice 2 ∧ (∀ i j k, case1271_twice i j k ≤ 2 * case1271_blue i j k) ∧ (∀ i j k, case1271_twice i j k = 2 ↔ i = 4 ∧ j = 1 ∧ k = 3) := by unfold Lines; decide

-- Class data row 1539 (excluding the header)
def case1539_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1539_regular_red : Lines case1539_red 2 := by unfold Lines; decide

theorem case1539_no_red : ¬ ContainsLatin case1539_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p3 =>
      step (h.1 1 1) (fun p4 =>
      step (h.1 1 4) (clash14 (h.2.1 1 0) p4) (clash04 (h.2.1 1 1) p3) (miss (a := x 1 4 2) (s 1 4 2)) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (miss (a := x 1 1 1) (s 1 1 1)) (miss (a := x 1 1 2) (s 1 1 2)) (miss (a := x 1 1 3) (s 1 1 3)) (clash01 (h.2.2 1 4) p2)) (miss (a := x 1 0 2) (s 1 0 2)) (clash01 (h.2.2 0 3) p0) (miss (a := x 1 0 4) (s 1 0 4)))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (fun p3 =>
      step (h.1 3 0) (fun p4 =>
      step (h.1 2 0) (clash32 (h.2.2 0 0) p4) (fun p5 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash21 (h.2.2 0 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p7 =>
      step (h.2.2 2 2) (clash12 (h.2.1 0 2) p1) (clash32 (h.2.1 1 2) p7) (miss (a := x 2 2 2) (s 2 2 2)) (miss (a := x 3 2 2) (s 3 2 2)) (miss (a := x 4 2 2) (s 4 2 2))) (clash03 (h.2.1 1 3) p6) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 3 0 1) (s 3 0 1)) (clash43 (h.2.2 0 2) p3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 0 4) (s 3 0 4))) (miss (a := x 4 0 3) (s 4 0 3)) (clash04 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case1539_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1539_regular_blue : Lines case1539_blue 3 := by unfold Lines; decide

theorem case1539_no_blue : ¬ ContainsLatin case1539_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (miss (a := x 1 0 1) (s 1 0 1)) (fun p5 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash01 (h.2.2 1 1) p1) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p4) (fun p7 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 1 1) p1) (miss (a := x 4 1 2) (s 4 1 2)) (clash14 (h.2.2 1 3) p6) (fun p8 =>
      step (h.2.2 3 4) (clash23 (h.2.1 0 4) p2) (clash43 (h.2.1 1 4) p7) (miss (a := x 2 3 4) (s 2 3 4)) (miss (a := x 3 3 4) (s 3 3 4)) (clash13 (h.2.1 4 4) p8)))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash01 (h.2.2 1 1) p1) (clash41 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 1 1) p1) (miss (a := x 4 1 2) (s 4 1 2)) (clash14 (h.2.2 1 3) p7) (fun p8 =>
      step (h.2.1 3 4) (clash13 (h.2.2 0 4) p5) (clash43 (h.2.2 1 4) p8) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4)))) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 3) p4) (clash04 (h.2.1 1 4) p5))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (miss (a := x 1 0 1) (s 1 0 1)) (fun p5 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash01 (h.2.2 1 1) p1) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash14 (h.2.1 1 3) p6) (fun p7 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 1 1) p1) (miss (a := x 4 1 2) (s 4 1 2)) (clash14 (h.2.2 1 3) p6) (fun p8 =>
      step (h.2.2 3 4) (clash23 (h.2.1 0 4) p2) (clash43 (h.2.1 1 4) p7) (miss (a := x 2 3 4) (s 2 3 4)) (miss (a := x 3 3 4) (s 3 3 4)) (clash13 (h.2.1 4 4) p8)))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p6 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash01 (h.2.2 1 1) p1) (fun p7 =>
      step (h.2.1 3 4) (clash13 (h.2.2 0 4) p5) (fun p8 =>
      step (h.1 2 1) (fun p9 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p9) (fun p10 =>
      step (h.1 1 3) (fun p11 =>
      step (h.1 1 2) (clash32 (h.2.1 1 0) p11) (fun p12 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p9) (clash34 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p13 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p11) (clash23 (h.2.2 3 1) p10) (fun p14 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash32 (h.2.1 3 2) p14) (fun p15 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.1 2 1) p10) (fun p16 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 1 2) (s 4 1 2)) (clash24 (h.2.2 2 2) p16) (clash34 (h.2.2 3 2) p14) (clash04 (h.2.2 4 2) p4)) (clash32 (h.2.2 2 3) p15) (miss (a := x 2 2 4) (s 2 2 4))) (clash03 (h.2.2 2 4) p2)) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4)))) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash21 (h.2.2 3 1) p10) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash03 (h.2.1 1 4) p5)) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (clash32 (h.2.2 1 4) p8)) (clash03 (h.2.2 2 4) p2) (miss (a := x 3 3 4) (s 3 3 4)) (miss (a := x 3 4 4) (s 3 4 4))) (clash41 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash04 (h.2.1 1 4) p5))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (miss (a := x 1 0 1) (s 1 0 1)) (fun p5 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash04 (h.2.1 1 2) p5) (fun p7 =>
      step (h.1 1 2) (fun p8 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p8) (clash13 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p9 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash14 (h.2.2 1 1) p6) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 4 2) (clash14 (h.2.2 2 0) p8) (miss (a := x 4 2 1) (s 4 2 1)) (fun p11 =>
      step (h.2.2 4 2) (clash34 (h.2.1 0 2) p3) (clash04 (h.2.1 1 2) p5) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 3 4 2) (s 3 4 2)) (clash24 (h.2.1 4 2) p11)) (miss (a := x 4 2 3) (s 4 2 3)) (clash12 (h.2.1 4 4) p10)))) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p7) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 4) p4)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.2.1 2 4) (clash12 (h.2.2 0 4) p5) (fun p6 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (fun p7 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash41 (h.2.2 1 1) p7) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 1 2) (fun p10 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p10) (fun p11 =>
      step (h.1 3 1) (fun p12 =>
      step (h.1 3 3) (clash13 (h.2.1 3 0) p12) (clash13 (h.2.2 3 1) p11) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p8) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p6)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash03 (h.2.1 1 4) p5)) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p9) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 4) p4)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 1 4) p6)) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 2 3 4) (s 2 3 4)) (clash02 (h.2.2 4 4) p4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (miss (a := x 1 0 1) (s 1 0 1)) (fun p5 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p6 =>
      step (h.1 1 3) (fun p7 =>
      step (h.1 1 2) (clash32 (h.2.1 1 0) p7) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p8) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (fun p10 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p10) (clash13 (h.2.2 2 3) p8) (fun p11 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash14 (h.2.2 1 1) p6) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p12 =>
      step (h.1 2 1) (fun p13 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p13) (fun p14 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p7) (clash43 (h.2.1 2 1) p14) (miss (a := x 2 3 2) (s 2 3 2)) (fun p15 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p5) (clash30 (h.2.1 2 3) p15) (fun p16 =>
      step (h.1 3 1) (clash23 (h.2.2 1 0) p13) (miss (a := x 3 1 1) (s 3 1 1)) (fun p17 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p7) (fun p18 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash30 (h.2.1 3 1) p18) (miss (a := x 3 0 2) (s 3 0 2)) (fun p19 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p19) (clash04 (h.2.2 1 3) p1) (miss (a := x 4 2 3) (s 4 2 3)) (clash24 (h.2.2 3 3) p15) (miss (a := x 4 4 3) (s 4 4 3))) (clash20 (h.2.1 3 4) p11)) (clash13 (h.2.1 3 2) p17) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash21 (h.2.1 3 4) p11))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p9)) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p10) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p12)))) (clash12 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4)))) (miss (a := x 1 2 4) (s 1 2 4))) (clash13 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (fun p8 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash31 (h.2.1 1 1) p8) (fun p9 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p2) (clash12 (h.2.2 3 1) p8) (fun p10 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p3) (clash04 (h.2.1 1 4) p5) (clash14 (h.1 2 4) p10) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash04 (h.2.1 1 4) p5))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p5 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 1 2) (s 4 1 2)) (fun p6 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 2 2) p6) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 1 0) (clash20 (h.2.1 1 0) p9) (miss (a := x 1 0 1) (s 1 0 1)) (clash40 (h.2.1 1 2) p5) (miss (a := x 1 0 3) (s 1 0 3)) (fun p10 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash20 (h.2.1 3 3) p7) (clash13 (h.2.2 0 4) p10))) (clash21 (h.2.2 2 1) p8) (miss (a := x 1 2 2) (s 1 2 2)) (clash31 (h.2.2 2 3) p7) (miss (a := x 1 2 4) (s 1 2 4))) (clash42 (h.2.2 2 2) p6) (clash32 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (clash03 (h.2.2 2 4) p2)) (clash04 (h.2.2 3 2) p3) (clash14 (h.2.2 4 2) p5)) (clash01 (h.2.2 4 3) p4) (fun p5 =>
      step (h.2.2 3 4) (clash23 (h.2.1 0 4) p2) (clash43 (h.2.1 1 4) p5) (miss (a := x 2 3 4) (s 2 3 4)) (miss (a := x 3 3 4) (s 3 3 4)) (fun p6 =>
      step (h.2.2 3 3) (clash23 (h.1 0 3) p3) (miss (a := x 1 3 3) (s 1 3 3)) (fun p7 =>
      step (h.2.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 2 0) (s 2 2 0)) (clash30 (h.1 2 3) p7) (fun p8 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p8) (fun p9 =>
      step (h.1 3 3) (fun p10 =>
      step (h.1 1 3) (clash31 (h.2.2 3 0) p10) (fun p11 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p8) (clash34 (h.2.2 4 1) p9) (fun p12 =>
      step (h.1 4 2) (fun p13 =>
      step (h.1 1 2) (clash41 (h.2.2 2 0) p13) (clash32 (h.2.1 1 1) p11) (miss (a := x 1 2 2) (s 1 2 2)) (fun p14 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash31 (h.2.1 1 1) p11) (fun p15 =>
      step (h.1 1 0) (fun p16 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p15) (miss (a := x 2 1 3) (s 2 1 3)) (fun p17 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p1) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p15) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p17))) (miss (a := x 1 0 1) (s 1 0 1)) (clash10 (h.2.1 1 2) p15) (miss (a := x 1 0 3) (s 1 0 3)) (clash40 (h.2.1 1 4) p5)) (clash21 (h.2.1 1 3) p14) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 4 2 1) (s 4 2 1)) (clash42 (h.2.1 4 2) p12) (miss (a := x 4 2 3) (s 4 2 3)) (clash04 (h.2.2 2 4) p2)) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p5)) (clash43 (h.2.1 3 1) p9) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4)))) (miss (a := x 3 3 3) (s 3 3 3)) (clash43 (h.1 4 3) p6)))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (fun p5 =>
      step (h.2.2 1 3) (clash03 (h.1 0 1) p1) (clash41 (h.2.1 1 3) p5) (miss (a := x 2 1 3) (s 2 1 3)) (miss (a := x 3 1 3) (s 3 1 3)) (fun p6 =>
      step (h.1 4 0) (fun p7 =>
      step (h.1 4 2) (clash02 (h.2.1 4 0) p7) (miss (a := x 4 2 1) (s 4 2 1)) (fun p8 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 2 2) p8) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p10 =>
      step (h.1 1 2) (fun p11 =>
      step (h.1 2 3) (fun p12 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p12) (clash24 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (fun p13 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (fun p14 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p15 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p11) (clash13 (h.2.1 1 1) p15) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p16 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (miss (a := x 4 3 1) (s 4 3 1)) (clash23 (h.2.1 4 2) p8) (clash04 (h.2.2 3 3) p3) (clash14 (h.2.2 3 4) p16))) (clash21 (h.2.2 1 2) p14) (clash41 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash41 (h.2.1 2 4) p13))) (clash23 (h.2.1 2 1) p10) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash21 (h.2.2 2 1) p10) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p5) (miss (a := x 1 2 4) (s 1 2 4))) (clash42 (h.2.2 2 2) p8) (clash32 (h.2.2 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash03 (h.2.2 2 4) p2)) (miss (a := x 4 2 3) (s 4 2 3)) (clash04 (h.2.2 2 4) p2)) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (clash10 (h.2.1 4 3) p6) (miss (a := x 4 0 4) (s 4 0 4)))) (fun p5 =>
      step (h.2.2 3 4) (clash23 (h.2.1 0 4) p2) (clash43 (h.2.1 1 4) p5) (miss (a := x 2 3 4) (s 2 3 4)) (miss (a := x 3 3 4) (s 3 3 4)) (fun p6 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 1 2) (s 4 1 2)) (fun p7 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 2 2) p7) (fun p8 =>
      step (h.2.2 4 3) (clash34 (h.2.1 0 3) p3) (clash43 (h.1 1 4) p5) (miss (a := x 2 4 3) (s 2 4 3)) (clash24 (h.2.1 3 3) p8) (miss (a := x 4 4 3) (s 4 4 3))) (clash03 (h.2.2 2 4) p2)) (clash42 (h.1 4 3) p6) (clash04 (h.2.2 4 2) p4)))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (clash12 (h.2.1 1 1) p5) (miss (a := x 1 2 2) (s 1 2 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash14 (h.2.2 1 1) p5) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p8 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (miss (a := x 4 2 1) (s 4 2 1)) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p10 =>
      step (h.1 2 4) (fun p11 =>
      step (h.1 2 1) (clash41 (h.2.1 2 0) p11) (miss (a := x 2 1 1) (s 2 1 1)) (fun p12 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 1 2) p12) (clash43 (h.2.2 2 2) p9) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p8)) (clash24 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash42 (h.2.2 2 2) p9) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 4 2 3) (s 4 2 3)) (clash12 (h.2.1 4 4) p8))) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 2 4) (s 1 2 4))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (fun p7 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 1 2) p5) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.2 2 1) p7) (clash32 (h.2.2 2 2) p8) (fun p9 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (miss (a := x 4 2 1) (s 4 2 1)) (clash34 (h.2.2 2 2) p8) (miss (a := x 4 2 3) (s 4 2 3)) (fun p10 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (fun p11 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (miss (a := x 4 3 1) (s 4 3 1)) (clash04 (h.2.2 3 2) p3) (fun p12 =>
      step (h.1 4 0) (fun p13 =>
      step (h.1 1 0) (clash41 (h.2.2 0 0) p13) (miss (a := x 1 0 1) (s 1 0 1)) (clash10 (h.2.1 1 2) p5) (miss (a := x 1 0 3) (s 1 0 3)) (fun p14 =>
      step (h.2.2 3 4) (clash24 (h.1 0 3) p3) (clash03 (h.2.1 1 4) p14) (miss (a := x 2 3 4) (s 2 3 4)) (miss (a := x 3 3 4) (s 3 3 4)) (clash23 (h.2.1 4 4) p10))) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (clash30 (h.2.1 4 3) p12) (miss (a := x 4 0 4) (s 4 0 4))) (clash23 (h.2.1 4 4) p10)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (clash21 (h.2.1 4 4) p10))) (miss (a := x 2 2 4) (s 2 2 4))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 1 2 2) (s 1 2 2)) (clash42 (h.2.1 1 3) p6) (miss (a := x 1 2 4) (s 1 2 4))) (clash01 (h.2.2 4 4) p4)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (clash12 (h.2.1 1 1) p5) (miss (a := x 1 2 2) (s 1 2 2)) (fun p6 =>
      step (h.1 1 3) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p6) (fun p8 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p7) (miss (a := x 1 0 1) (s 1 0 1)) (fun p9 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash14 (h.2.2 1 1) p5) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (miss (a := x 4 2 1) (s 4 2 1)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p12 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p7) (clash23 (h.2.1 2 1) p12) (miss (a := x 2 3 2) (s 2 3 2)) (fun p13 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (miss (a := x 4 3 1) (s 4 3 1)) (clash23 (h.2.1 4 2) p11) (clash24 (h.2.2 3 3) p13) (clash04 (h.2.2 3 4) p3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash42 (h.2.2 2 2) p11) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 4 2 3) (s 4 2 3)) (clash12 (h.2.1 4 4) p10))) (miss (a := x 1 0 3) (s 1 0 3)) (clash40 (h.2.1 1 4) p8))) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 2 4) (s 1 2 4))) (fun p5 =>
      step (h.2.2 0 2) (clash12 (h.1 0 0) p0) (clash10 (h.2.1 1 2) p5) (fun p6 =>
      step (h.2.2 1 1) (clash01 (h.2.1 0 1) p0) (clash21 (h.1 1 1) p5) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 3 1 1) (s 3 1 1)) (fun p7 =>
      step (h.1 4 4) (fun p8 =>
      step (h.1 4 0) (clash40 (h.2.1 4 0) p8) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 0 2) (s 4 0 2)) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash43 (h.2.2 0 3) p9) (fun p10 =>
      step (h.1 1 0) (fun p11 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p11) (fun p12 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (clash32 (h.2.1 1 1) p12) (miss (a := x 1 2 2) (s 1 2 2)) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p13) (fun p14 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p15 =>
      step (h.1 2 4) (clash42 (h.2.2 4 0) p8) (clash24 (h.2.1 2 1) p15) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p14)) (clash02 (h.2.1 2 2) p6) (clash12 (h.2.2 2 3) p13) (miss (a := x 2 2 4) (s 2 2 4)))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 1) (s 1 0 1)) (clash10 (h.2.1 1 2) p5) (miss (a := x 1 0 3) (s 1 0 3)) (clash31 (h.2.2 0 4) p10))) (miss (a := x 4 0 4) (s 4 0 4))) (clash14 (h.2.1 4 1) p7) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 4 0 2) (s 4 0 2))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p8 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash13 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (fun p10 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p10) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p12 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p3) (miss (a := x 3 1 1) (s 3 1 1)) (fun p13 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p10) (clash13 (h.2.2 2 3) p6) (fun p14 =>
      step (h.2.1 4 4) (miss (a := x 4 0 4) (s 4 0 4)) (clash24 (h.2.2 1 4) p11) (clash34 (h.2.2 2 4) p14) (clash14 (h.2.2 3 4) p9) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p11)) (clash10 (h.2.1 2 4) p11))) (clash12 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4)))) (clash41 (h.2.1 1 2) p7) (clash21 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash24 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 1) (s 1 0 1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p6 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (fun p7 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p9 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p3) (miss (a := x 3 1 1) (s 3 1 1)) (fun p10 =>
      step (h.1 3 3) (fun p11 =>
      step (h.1 1 3) (clash31 (h.2.2 3 0) p11) (fun p12 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p11) (clash12 (h.2.2 3 1) p12) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash03 (h.2.1 1 4) p5)) (clash03 (h.2.1 3 1) p9) (clash13 (h.2.1 3 2) p10) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p8)) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p6) (clash13 (h.2.2 0 4) p5))) (clash02 (h.2.1 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (clash12 (h.2.2 0 4) p5))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.2.1 1 4) (clash04 (h.1 1 0) p5) (miss (a := x 1 1 4) (s 1 1 4)) (miss (a := x 1 2 4) (s 1 2 4)) (fun p6 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (miss (a := x 4 3 1) (s 4 3 1)) (fun p7 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p4) (miss (a := x 4 2 1) (s 4 2 1)) (clash32 (h.2.1 4 2) p7) (miss (a := x 4 2 3) (s 4 2 3)) (fun p8 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash04 (h.2.2 1 1) p3) (miss (a := x 4 1 2) (s 4 1 2)) (fun p9 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash01 (h.2.2 1 1) p3) (fun p10 =>
      step (h.2.2 4 2) (clash04 (h.2.1 0 2) p0) (clash14 (h.2.1 1 2) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 3 4 2) (s 3 4 2)) (clash34 (h.2.1 4 2) p7)) (clash41 (h.2.2 1 3) p9) (miss (a := x 1 1 4) (s 1 1 4))) (clash21 (h.2.1 4 4) p8))) (clash04 (h.2.2 3 3) p1) (clash14 (h.2.2 3 4) p6)) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 0 1) (s 1 0 1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p6 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p7 =>
      step (h.1 4 0) (fun p8 =>
      step (h.2.1 1 0) (clash40 (h.1 1 0) p5) (miss (a := x 1 1 0) (s 1 1 0)) (clash01 (h.2.2 2 0) p4) (fun p9 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p9) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.1 2 1) p10) (fun p11 =>
      step (h.1 2 4) (fun p12 =>
      step (h.1 2 1) (clash41 (h.2.1 2 0) p12) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p11) (miss (a := x 2 1 3) (s 2 1 3)) (fun p13 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p9) (clash03 (h.2.1 3 1) p7) (fun p14 =>
      step (h.1 3 1) (fun p15 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p12) (clash04 (h.2.1 3 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (fun p16 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p17 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 1 2) (s 4 1 2)) (clash24 (h.2.2 2 2) p11) (clash34 (h.2.2 3 2) p14) (clash14 (h.2.2 4 2) p17)) (clash31 (h.2.2 4 3) p16) (clash01 (h.2.2 4 4) p2)) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 1 1) (s 3 1 1)) (clash31 (h.2.1 3 2) p14) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p13)) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4)))) (clash34 (h.2.1 2 1) p10) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash02 (h.2.1 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 4 0) (s 1 4 0))) (clash34 (h.2.2 0 1) p7) (miss (a := x 4 0 2) (s 4 0 2)) (clash24 (h.2.2 0 3) p6) (miss (a := x 4 0 4) (s 4 0 4))) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p6) (clash13 (h.2.2 0 4) p5)) (clash12 (h.2.2 0 4) p5))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 2) (clash02 (h.2.1 1 0) p5) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p7 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash31 (h.2.1 1 1) p7) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p8) (clash01 (h.2.2 4 3) p2) (fun p9 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p8) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 3 1) (clash03 (h.2.2 1 0) p3) (miss (a := x 3 1 1) (s 3 1 1)) (clash13 (h.2.2 1 2) p8) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p10)))) (clash21 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 1) (s 1 0 1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (fun p8 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p8) (miss (a := x 2 1 3) (s 2 1 3)) (fun p9 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p1) (clash04 (h.2.1 1 4) p5) (clash14 (h.2.1 2 4) p9) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash02 (h.2.1 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (clash12 (h.2.2 0 4) p5)) (clash01 (h.2.2 4 3) p2) (clash04 (h.2.1 1 4) p5))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (clash32 (h.2.1 1 1) p6) (miss (a := x 1 2 2) (s 1 2 2)) (fun p7 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash01 (h.2.2 1 1) p3) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p8) (clash01 (h.2.2 4 3) p2) (fun p9 =>
      step (h.2.1 2 2) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 1 2) p8) (fun p10 =>
      step (h.2.2 2 1) (clash12 (h.2.1 0 1) p3) (clash32 (h.2.1 1 1) p6) (clash21 (h.1 2 2) p10) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 4 2 1) (s 4 2 1))) (miss (a := x 2 3 2) (s 2 3 2)) (miss (a := x 2 4 2) (s 2 4 2)))) (clash21 (h.2.1 1 3) p7) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 0 1) (s 1 0 1)) (clash01 (h.2.2 0 2) p0) (miss (a := x 1 0 3) (s 1 0 3)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash01 (h.2.2 1 1) p3) (clash41 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.2 2 1) p8) (fun p11 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p9) (fun p12 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p13 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p9) (clash23 (h.2.2 3 1) p12) (fun p14 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 1 2) (s 4 1 2)) (clash24 (h.2.2 2 2) p11) (clash34 (h.2.2 3 2) p14) (clash14 (h.2.2 4 2) p6)) (miss (a := x 3 3 3) (s 3 3 3)) (miss (a := x 3 3 4) (s 3 3 4))) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p10) (clash13 (h.2.2 0 4) p5)) (miss (a := x 2 3 2) (s 2 3 2)) (clash03 (h.2.1 2 3) p10) (miss (a := x 2 3 4) (s 2 3 4))) (clash02 (h.2.1 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (clash12 (h.2.2 0 4) p5)) (clash23 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 2 2) (s 1 2 2)) (clash12 (h.2.1 1 3) p7) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 3) p2) (clash04 (h.2.1 1 4) p5))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case1539_partition : ∀ i j k, case1539_red i j k + case1539_blue i j k = 1 := by decide


def case1539_twice (i j k : Fin 5) : ℕ :=
  (([1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case1539_degree_two : Lines case1539_twice 2 ∧ (∀ i j k, case1539_twice i j k ≤ 2 * case1539_blue i j k) ∧ (∀ i j k, case1539_twice i j k = 2 ↔ i = 2 ∧ j = 3 ∧ k = 1) := by unfold Lines; decide

-- Class data row 2126 (excluding the header)
def case2126_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2126_regular_red : Lines case2126_red 2 := by unfold Lines; decide

theorem case2126_no_red : ¬ ContainsLatin case2126_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash01 (h.2.2 2 2) p1) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (clash13 (h.2.1 1 1) p3) (miss (a := x 1 3 2) (s 1 3 2)) (clash23 (h.2.1 1 3) p4) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 2) (s 1 1 2)) (miss (a := x 1 1 3) (s 1 1 3)) (clash01 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p4 =>
      step (h.1 1 4) (clash04 (h.2.1 1 0) p3) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p4) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash01 (h.2.2 2 3) p2) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case2126_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2126_regular_blue : Lines case2126_blue 3 := by unfold Lines; decide

theorem case2126_no_blue : ¬ ContainsLatin case2126_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 2) (fun p5 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p5) (miss (a := x 1 3 1) (s 1 3 1)) (clash01 (h.2.2 3 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p7 =>
      step (h.2.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 2 0) p5) (miss (a := x 3 3 0) (s 3 3 0)) (fun p8 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p8) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (clash02 (h.2.2 4 3) p4) (fun p9 =>
      step (h.1 2 1) (fun p10 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p10) (fun p11 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 1 1) p1) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 3 1) p11) (clash13 (h.2.2 4 1) p7)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash02 (h.2.2 1 1) p1) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash41 (h.2.1 2 4) p9)))) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (clash34 (h.2.1 1 4) p6))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash24 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (fun p6 =>
      step (h.1 1 3) (fun p7 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p7) (fun p8 =>
      step (h.1 2 4) (fun p9 =>
      step (h.2.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 2 0) (s 4 2 0)) (clash14 (h.2.2 3 0) p7) (clash24 (h.2.2 4 0) p9)) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (clash02 (h.2.2 4 3) p4) (clash12 (h.2.2 4 4) p6)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 1) (s 1 3 1)) (clash01 (h.2.2 3 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p6))) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 2) (fun p5 =>
      step (h.2.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 2 0) p5) (miss (a := x 3 3 0) (s 3 3 0)) (fun p6 =>
      step (h.1 4 4) (clash34 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (clash40 (h.2.1 4 1) p7) (miss (a := x 4 0 2) (s 4 0 2)) (miss (a := x 4 0 3) (s 4 0 3)) (fun p8 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p10 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p11 =>
      step (h.1 3 2) (clash13 (h.2.2 2 0) p5) (miss (a := x 3 2 1) (s 3 2 1)) (fun p12 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash21 (h.2.1 3 2) p12) (miss (a := x 3 1 3) (s 3 1 3)) (fun p13 =>
      step (h.1 2 1) (fun p14 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p14) (fun p15 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (clash23 (h.2.2 3 1) p15) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p3) (clash13 (h.2.1 3 4) p13)) (clash03 (h.2.1 2 2) p10) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash02 (h.2.2 1 1) p1) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash32 (h.2.2 1 4) p13))) (clash02 (h.2.1 3 3) p9) (miss (a := x 3 2 4) (s 3 2 4))) (clash21 (h.2.2 0 2) p10) (clash31 (h.2.2 0 3) p9) (miss (a := x 1 0 4) (s 1 0 4))) (clash32 (h.2.2 0 3) p9) (clash42 (h.2.2 0 4) p8)) (clash43 (h.2.2 0 4) p8))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (fun p5 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 1 1) p1) (clash12 (h.2.2 2 1) p5) (fun p6 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (clash23 (h.2.2 3 1) p6) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p3) (fun p7 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p8 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash20 (h.2.1 1 1) p5) (fun p9 =>
      step (h.2.2 3 2) (clash32 (h.1 0 3) p3) (clash03 (h.2.1 1 2) p9) (clash12 (h.1 2 3) p6) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 4 3 2) (s 4 3 2))) (clash31 (h.2.2 0 3) p8) (miss (a := x 1 0 4) (s 1 0 4))) (clash30 (h.2.1 3 4) p7))) (miss (a := x 2 4 1) (s 2 4 1))) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p5) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p6 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p5) (miss (a := x 1 3 1) (s 1 3 1)) (clash01 (h.2.2 3 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p6))) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 1 2) p5) (clash04 (h.2.2 1 3) p1) (fun p6 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p7 =>
      step (h.1 2 1) (fun p8 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p8) (fun p9 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p8) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p11 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash40 (h.2.1 1 1) p11) (clash10 (h.2.1 1 2) p5) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (fun p13 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash10 (h.2.1 1 2) p5) (clash20 (h.2.1 2 2) p13) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 4 0 2) (s 4 0 2))) (clash42 (h.2.1 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 1 4 2) (s 1 4 2)) (clash21 (h.2.2 4 3) p10) (clash01 (h.2.2 4 4) p4)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash32 (h.2.2 1 1) p7) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p6)) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p6))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p5) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p6 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p5) (miss (a := x 1 3 1) (s 1 3 1)) (fun p7 =>
      step (h.2.2 0 2) (clash02 (h.1 0 0) p0) (clash30 (h.2.1 1 2) p7) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (clash02 (h.2.1 2 2) p8) (fun p9 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (fun p10 =>
      step (h.1 3 2) (fun p11 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p11) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash31 (h.2.2 4 1) p12) (miss (a := x 1 4 2) (s 1 4 2)) (fun p13 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p14 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (clash43 (h.2.1 3 1) p12) (miss (a := x 3 3 2) (s 3 3 2)) (fun p15 =>
      step (h.2.1 4 3) (miss (a := x 4 0 3) (s 4 0 3)) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 2 3) p9) (clash34 (h.2.2 3 3) p15) (miss (a := x 4 4 3) (s 4 4 3))) (clash03 (h.2.2 3 4) p3)) (clash30 (h.2.1 1 2) p7) (clash40 (h.2.1 1 3) p13) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 1 4) p6)) (clash03 (h.2.2 4 2) p4) (miss (a := x 3 4 3) (s 3 4 3)) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 2 2) p10) (clash23 (h.2.2 2 3) p9) (miss (a := x 3 2 4) (s 3 2 4))) (clash24 (h.2.2 2 3) p9) (clash14 (h.2.2 2 4) p6)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 4 0 2) (s 4 0 2))) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3))) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 2) (clash32 (h.2.1 1 0) p6) (clash01 (h.2.2 2 1) p2) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 1 1) (s 4 1 1)) (clash14 (h.2.2 1 2) p5) (clash04 (h.2.2 1 3) p1) (fun p8 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p9 =>
      step (h.1 2 1) (fun p10 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (clash13 (h.2.1 3 1) p9) (miss (a := x 3 3 2) (s 3 3 2)) (fun p11 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash30 (h.2.1 3 3) p11) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.2.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 1 0) (s 4 1 0)) (miss (a := x 4 2 0) (s 4 2 0)) (clash14 (h.2.2 3 0) p6) (clash34 (h.2.2 4 0) p13)) (clash14 (h.2.1 3 1) p9) (clash03 (h.2.2 4 2) p4) (miss (a := x 3 4 3) (s 3 4 3)) (miss (a := x 3 4 4) (s 3 4 4)))) (clash03 (h.2.2 3 4) p3)) (clash32 (h.2.2 1 1) p9) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p8)) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p8)))) (miss (a := x 1 3 1) (s 1 3 1)) (clash13 (h.2.1 1 2) p5) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.2.1 2 2) (clash12 (h.2.2 0 2) p5) (miss (a := x 2 1 2) (s 2 1 2)) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (clash24 (h.2.2 2 2) p7) (fun p8 =>
      step (h.1 3 2) (fun p9 =>
      step (h.1 1 2) (clash31 (h.2.2 2 0) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash24 (h.2.1 1 1) p10) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (fun p11 =>
      step (h.1 1 3) (fun p12 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p12) (fun p13 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p12) (clash24 (h.2.2 3 1) p13) (miss (a := x 4 3 2) (s 4 3 2)) (clash23 (h.2.1 4 3) p8) (miss (a := x 4 3 4) (s 4 3 4))) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 1) (s 1 3 1)) (clash01 (h.2.2 3 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p11))) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p7) (clash43 (h.2.2 2 3) p8) (miss (a := x 3 2 4) (s 3 2 4))) (clash04 (h.2.2 2 4) p2)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 4 2) (s 2 4 2))) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 2 1) (s 4 2 1)) (fun p8 =>
      step (h.1 3 2) (fun p9 =>
      step (h.1 1 2) (clash31 (h.2.2 2 0) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash24 (h.2.1 1 1) p10) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (fun p11 =>
      step (h.1 1 3) (fun p12 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p12) (fun p13 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (clash31 (h.2.1 2 1) p13) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (fun p15 =>
      step (h.1 2 4) (fun p16 =>
      step (h.1 3 0) (clash20 (h.2.1 3 0) p9) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (fun p17 =>
      step (h.2.1 4 4) (clash34 (h.2.2 0 4) p17) (clash24 (h.2.2 1 4) p14) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (clash02 (h.2.2 4 3) p4) (clash12 (h.2.2 4 4) p11)) (clash12 (h.2.2 0 3) p5) (clash10 (h.2.1 2 4) p14))) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 1) (s 1 3 1)) (clash01 (h.2.2 3 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p11))) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 3 2 1) (s 3 2 1)) (clash43 (h.2.2 2 2) p8) (clash23 (h.2.2 2 3) p7) (miss (a := x 3 2 4) (s 3 2 4))) (clash24 (h.2.2 2 3) p7) (clash04 (h.2.2 2 4) p2)) (miss (a := x 2 3 3) (s 2 3 3)) (clash02 (h.2.2 4 3) p4)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.2.1 4 3) (miss (a := x 4 0 3) (s 4 0 3)) (clash14 (h.2.2 1 3) p6) (fun p7 =>
      step (h.2.1 3 3) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p5) (clash32 (h.2.2 0 3) p8) (fun p9 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.1 2 1) p10) (fun p11 =>
      step (h.2.2 3 2) (clash32 (h.1 0 3) p3) (clash03 (h.2.1 1 2) p5) (clash23 (h.2.1 2 2) p11) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 4 3 2) (s 4 3 2))) (clash42 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p9))) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 2 3) p7) (clash03 (h.2.2 3 3) p3) (miss (a := x 3 4 3) (s 3 4 3))) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 1 2) p6) (fun p7 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.1 3 2) p7) (clash03 (h.2.2 3 3) p3) (miss (a := x 3 4 3) (s 3 4 3))) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 4 2) p4)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (miss (a := x 1 3 1) (s 1 3 1)) (clash01 (h.2.2 3 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash24 (h.2.1 1 1) p8) (miss (a := x 1 4 2) (s 1 4 2)) (fun p9 =>
      step (h.1 2 4) (fun p10 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p10) (fun p11 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p6) (clash31 (h.2.1 2 1) p11) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 0 2) p5) (fun p13 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash12 (h.2.2 2 1) p8) (fun p14 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p14) (fun p15 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (clash23 (h.2.2 3 1) p11) (miss (a := x 3 3 2) (s 3 3 2)) (clash23 (h.2.1 3 3) p15) (clash13 (h.2.2 3 4) p7)) (miss (a := x 3 2 4) (s 3 2 4))) (clash02 (h.2.1 2 3) p13) (miss (a := x 2 2 4) (s 2 2 4))) (clash10 (h.2.1 2 4) p12))) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (clash12 (h.2.2 4 3) p9) (clash02 (h.2.2 4 4) p4)) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash32 (h.2.1 1 4) p7))) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (clash42 (h.2.1 1 1) p6) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 1 3) (fun p8 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p8) (miss (a := x 1 1 1) (s 1 1 1)) (fun p9 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p8) (fun p10 =>
      step (h.2.1 4 1) (clash04 (h.2.2 0 1) p0) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 2 1) (s 4 2 1)) (clash24 (h.2.2 3 1) p10) (clash14 (h.2.2 4 1) p6)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 1) (s 1 3 1)) (clash01 (h.2.2 3 2) p3) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p7))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (miss (a := x 1 3 1) (s 1 3 1)) (clash03 (h.2.1 1 2) p5) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.2.2 0 2) (clash12 (h.1 0 0) p0) (clash32 (h.1 1 0) p5) (fun p6 =>
      step (h.2.2 3 2) (clash42 (h.1 0 3) p3) (fun p7 =>
      step (h.1 1 1) (fun p8 =>
      step (h.2.2 4 3) (clash14 (h.2.1 0 3) p1) (clash04 (h.2.1 1 3) p5) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p10 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (clash21 (h.2.2 2 1) p10) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p11 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p3) (clash24 (h.2.1 1 4) p11) (clash34 (h.1 2 4) p9) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash02 (h.2.1 2 2) p6) (clash42 (h.2.1 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 4 3) (s 3 4 3)) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 1 1 1) (s 1 1 1)) (clash31 (h.2.1 1 2) p7) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash03 (h.2.1 2 2) p6) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 4 3 2) (s 4 3 2))) (miss (a := x 3 0 2) (s 3 0 2)) (miss (a := x 4 0 2) (s 4 0 2))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p7 =>
      step (h.1 2 4) (fun p8 =>
      step (h.2.2 1 3) (clash31 (h.2.1 0 3) p1) (clash41 (h.2.1 1 3) p6) (miss (a := x 2 1 3) (s 2 1 3)) (miss (a := x 3 1 3) (s 3 1 3)) (fun p9 =>
      step (h.2.2 3 2) (clash03 (h.2.1 0 2) p0) (clash13 (h.2.1 1 2) p7) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash32 (h.2.1 2 2) p10) (fun p11 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash20 (h.2.1 2 3) p11) (fun p12 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (fun p13 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p13) (clash13 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (fun p14 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (fun p15 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p8) (clash34 (h.2.1 3 1) p15) (fun p16 =>
      step (h.1 3 2) (fun p17 =>
      step (h.1 1 2) (clash31 (h.2.2 2 0) p17) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p18 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p12) (clash34 (h.1 4 1) p9) (clash14 (h.2.2 2 4) p18) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 3 2 1) (s 3 2 1)) (clash42 (h.2.1 3 2) p16) (clash23 (h.2.2 2 3) p11) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 4 3) (s 3 4 3)) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.1 3 4) p14))) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p12))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 4 3 2) (s 4 3 2)))) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (clash12 (h.2.2 4 3) p6) (clash02 (h.2.2 4 4) p2)) (clash41 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (fun p9 =>
      step (h.1 3 0) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p9) (clash13 (h.2.2 1 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (fun p11 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (fun p12 =>
      step (h.1 3 4) (clash04 (h.2.1 3 0) p10) (clash13 (h.2.2 4 1) p7) (fun p13 =>
      step (h.1 3 2) (clash02 (h.2.1 3 0) p10) (miss (a := x 3 2 1) (s 3 2 1)) (clash42 (h.2.1 3 2) p13) (fun p14 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (fun p15 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 1 2) p6) (clash24 (h.2.2 2 2) p15) (miss (a := x 4 3 2) (s 4 3 2)) (clash34 (h.2.2 4 2) p13)) (clash32 (h.2.2 2 3) p14) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 4 3) (s 3 4 3)) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.1 3 4) p11))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p8)) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (clash02 (h.2.1 1 1) p5) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (fun p7 =>
      step (h.1 2 4) (fun p8 =>
      step (h.1 2 1) (clash41 (h.2.1 2 0) p8) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (fun p11 =>
      step (h.1 1 1) (fun p12 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p12) (miss (a := x 1 3 1) (s 1 3 1)) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p8) (fun p14 =>
      step (h.2.2 2 1) (clash12 (h.2.1 0 1) p3) (clash02 (h.2.1 1 1) p5) (clash32 (h.2.1 2 1) p14) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 4 2 1) (s 4 2 1))) (clash12 (h.2.2 3 2) p13) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p6)) (miss (a := x 1 1 1) (s 1 1 1)) (clash31 (h.2.2 1 2) p11) (clash41 (h.2.1 1 3) p7) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p9)) (clash10 (h.2.1 2 4) p9))) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (clash12 (h.2.2 4 3) p7) (clash02 (h.2.2 4 4) p2)) (clash01 (h.2.2 4 4) p2))) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (clash42 (h.2.1 1 1) p6) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 1) (fun p9 =>
      step (h.1 1 1) (clash21 (h.2.2 1 0) p9) (miss (a := x 1 1 1) (s 1 1 1)) (fun p10 =>
      step (h.1 1 3) (fun p11 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p9) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (fun p12 =>
      step (h.1 3 0) (fun p13 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (clash13 (h.2.2 1 2) p10) (miss (a := x 3 1 3) (s 3 1 3)) (fun p14 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p8) (clash34 (h.2.2 1 4) p14) (clash14 (h.2.2 2 4) p7) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p8)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 1 3 1) (s 1 3 1)) (clash13 (h.2.1 1 2) p10) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p7)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p8)))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (miss (a := x 1 3 1) (s 1 3 1)) (fun p8 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (clash31 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 2 4) (fun p10 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p10) (fun p11 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (clash31 (h.2.1 2 1) p11) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (fun p13 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (fun p14 =>
      step (h.1 3 2) (clash13 (h.2.2 2 0) p7) (miss (a := x 3 2 1) (s 3 2 1)) (clash23 (h.2.2 2 2) p14) (fun p15 =>
      step (h.1 3 3) (miss (a := x 3 3 0) (s 3 3 0)) (clash23 (h.2.2 3 1) p11) (miss (a := x 3 3 2) (s 3 3 2)) (clash23 (h.2.1 3 3) p15) (clash03 (h.2.2 3 4) p1)) (miss (a := x 3 2 4) (s 3 2 4))) (clash02 (h.2.1 2 3) p13) (miss (a := x 2 2 4) (s 2 2 4))) (clash10 (h.2.1 2 4) p12))) (clash12 (h.2.2 3 2) p8) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (clash02 (h.2.2 4 3) p2) (clash12 (h.2.2 4 4) p6)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p6))) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 3) (fun p7 =>
      step (h.1 1 2) (clash32 (h.2.1 1 0) p7) (clash01 (h.2.2 2 1) p4) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p5) (fun p10 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p1) (clash24 (h.2.1 1 4) p8) (clash04 (h.2.1 2 4) p10) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p8))) (miss (a := x 1 3 1) (s 1 3 1)) (clash13 (h.2.1 1 2) p6) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (clash02 (h.2.1 1 1) p5) (miss (a := x 1 2 2) (s 1 2 2)) (miss (a := x 1 2 3) (s 1 2 3)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p6))) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 0 2) p0) (clash12 (h.2.2 0 3) p5) (fun p6 =>
      step (h.1 2 1) (fun p7 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p7) (miss (a := x 2 4 1) (s 2 4 1)) (miss (a := x 2 4 2) (s 2 4 2)) (clash02 (h.2.2 4 3) p2) (clash04 (h.2.1 2 4) p6)) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 1 2) (s 2 1 2)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case2126_partition : ∀ i j k, case2126_red i j k + case2126_blue i j k = 1 := by decide


def case2126_twice (i j k : Fin 5) : ℕ :=
  (([0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2126_degree_two : Lines case2126_twice 2 ∧ (∀ i j k, case2126_twice i j k ≤ 2 * case2126_blue i j k) ∧ (∀ i j k, case2126_twice i j k = 2 ↔ i = 1 ∧ j = 4 ∧ k = 1) := by unfold Lines; decide

-- Class data row 2603 (excluding the header)
def case2603_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2603_regular_red : Lines case2603_red 2 := by unfold Lines; decide

theorem case2603_no_red : ¬ ContainsLatin case2603_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash12 (h.2.1 1 1) p3) (miss (a := x 1 2 2) (s 1 2 2)) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p5 =>
      step (h.1 1 4) (fun p6 =>
      step (h.1 0 4) (clash10 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 0 3) (fun p8 =>
      step (h.1 1 0) (clash40 (h.2.1 1 0) p6) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (miss (a := x 2 3 1) (s 2 3 1)) (clash12 (h.2.2 3 2) p5) (miss (a := x 2 3 3) (s 2 3 3)) (fun p10 =>
      step (h.1 4 3) (clash04 (h.2.2 3 0) p8) (miss (a := x 4 3 1) (s 4 3 1)) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash24 (h.2.2 3 4) p10)))) (clash43 (h.2.1 0 1) p7) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 1 4 1) (s 1 4 1)) (clash34 (h.2.1 1 2) p5) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash23 (h.2.1 1 3) p4) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 2) (s 1 1 2)) (miss (a := x 1 1 3) (s 1 1 3)) (clash01 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p4 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash21 (h.2.1 1 1) p4) (miss (a := x 1 1 2) (s 1 1 2)) (miss (a := x 1 1 3) (s 1 1 3)) (fun p5 =>
      step (h.1 1 4) (clash04 (h.2.1 1 0) p3) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash43 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 3 0) (clash13 (h.2.2 0 0) p3) (miss (a := x 3 0 1) (s 3 0 1)) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p9 =>
      step (h.1 2 4) (miss (a := x 2 4 0) (s 2 4 0)) (clash04 (h.2.1 2 1) p9) (miss (a := x 2 4 2) (s 2 4 2)) (fun p10 =>
      step (h.1 2 1) (fun p11 =>
      step (h.2.1 3 0) (clash13 (h.2.2 0 0) p3) (clash23 (h.2.2 1 0) p11) (miss (a := x 3 2 0) (s 3 2 0)) (miss (a := x 3 3 0) (s 3 3 0)) (miss (a := x 3 4 0) (s 3 4 0))) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash41 (h.2.1 2 3) p10) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 2 4 4) (s 2 4 4))) (clash32 (h.2.2 0 2) p8) (miss (a := x 2 0 3) (s 2 0 3)) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 0 4) (s 3 0 4))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4)))) (miss (a := x 1 2 2) (s 1 2 2)) (clash01 (h.2.2 2 3) p2) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case2603_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2603_regular_blue : Lines case2603_blue 3 := by unfold Lines; decide

theorem case2603_no_blue : ¬ ContainsLatin case2603_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 2) (fun p5 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash21 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p6 =>
      step (h.2.1 4 4) (fun p7 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p9 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash31 (h.2.2 0 1) p9) (fun p10 =>
      step (h.1 1 1) (clash21 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p10) (fun p11 =>
      step (h.1 3 4) (fun p12 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p12) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (fun p13 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p5) (fun p14 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p14) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (fun p15 =>
      step (h.1 2 3) (fun p16 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p12) (miss (a := x 2 4 1) (s 2 4 1)) (fun p17 =>
      step (h.2.1 4 2) (clash42 (h.1 4 0) p7) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 4 2) p17)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p15)) (clash12 (h.2.2 3 1) p14) (miss (a := x 2 3 2) (s 2 3 2)) (clash03 (h.2.1 2 3) p8) (miss (a := x 2 3 4) (s 2 3 4)))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p13))) (clash04 (h.2.1 3 1) p9) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 1 1 4) (s 1 1 4))) (clash21 (h.2.2 0 3) p8) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p8) (clash43 (h.2.2 0 4) p7)) (clash42 (h.2.2 0 4) p7)) (clash04 (h.1 4 1) p6) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 2 1) (s 1 2 1)) (fun p5 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (fun p6 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash32 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p8 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p9) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (fun p10 =>
      step (h.1 1 3) (fun p11 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p11) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p5) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p13 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p11) (clash23 (h.2.1 2 1) p13) (miss (a := x 2 3 2) (s 2 3 2)) (clash03 (h.2.1 2 3) p8) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 2) p5) (clash02 (h.2.1 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 1 4) (s 1 1 4))) (clash03 (h.2.1 1 1) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p10))) (clash20 (h.2.1 1 2) p5) (clash21 (h.2.2 0 3) p8) (miss (a := x 1 0 4) (s 1 0 4))) (clash10 (h.2.1 2 4) p7))) (clash13 (h.2.2 2 2) p5) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 2) (fun p5 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash21 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p6 =>
      step (h.1 4 4) (clash14 (h.2.1 4 0) p6) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash42 (h.2.1 4 1) p7) (miss (a := x 4 2 2) (s 4 2 2)) (fun p8 =>
      step (h.1 3 2) (clash13 (h.2.2 2 0) p5) (miss (a := x 3 2 1) (s 3 2 1)) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p10 =>
      step (h.1 2 3) (fun p11 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p11) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash41 (h.2.2 4 1) p7) (miss (a := x 1 4 2) (s 1 4 2)) (fun p13 =>
      step (h.2.2 1 3) (clash13 (h.1 0 1) p1) (clash41 (h.2.1 1 3) p13) (miss (a := x 2 1 3) (s 2 1 3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash03 (h.1 4 1) p6)) (clash21 (h.2.2 4 4) p12))) (clash23 (h.2.1 2 1) p10) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash32 (h.2.2 2 2) p9) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash43 (h.2.2 2 3) p8) (miss (a := x 3 2 4) (s 3 2 4))) (clash04 (h.2.2 2 4) p2)) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 2 1) (s 1 2 1)) (fun p5 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (fun p6 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash23 (h.2.2 1 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (fun p7 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 1 2) p6) (clash13 (h.2.2 2 2) p5) (fun p8 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.1 1 3) (clash21 (h.2.2 3 0) p10) (clash41 (h.2.2 3 1) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p10) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (fun p12 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p13 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p14 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p14) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p13) (clash10 (h.2.1 3 4) p7)) (clash20 (h.2.1 1 2) p5) (clash21 (h.2.2 0 3) p13) (miss (a := x 1 0 4) (s 1 0 4))) (clash40 (h.2.1 2 4) p12)))) (clash42 (h.2.2 3 1) p9) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash34 (h.2.2 3 2) p8) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 3 4 2) (s 3 4 2)))) (clash12 (h.2.2 2 2) p5) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 4 2) p4)) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p6 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (miss (a := x 4 2 2) (s 4 2 2)) (fun p8 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (fun p9 =>
      step (h.2.1 1 2) (clash41 (h.2.2 0 2) p7) (clash02 (h.1 1 1) p5) (clash21 (h.2.2 2 2) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 4 2) (s 1 4 2))) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash12 (h.2.1 4 4) p6)) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p6))) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 1 2) p5) (fun p6 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (clash32 (h.2.2 2 2) p6) (fun p7 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p7) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p10) (miss (a := x 2 4 1) (s 2 4 1)) (fun p11 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p9) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p12 =>
      step (h.1 3 3) (clash23 (h.2.2 3 0) p10) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.1 3 4) p12))) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash13 (h.2.1 2 1) p9) (miss (a := x 2 3 2) (s 2 3 2)) (clash23 (h.2.1 2 3) p7) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 1 2) p5) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p8))) (miss (a := x 2 2 4) (s 2 2 4))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (fun p8 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash30 (h.2.1 1 1) p6) (clash41 (h.2.2 0 2) p8) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p6) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p9) (fun p10 =>
      step (h.2.2 2 4) (clash14 (h.1 0 2) p2) (clash42 (h.2.1 1 4) p10) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 3 2 4) (s 3 2 4)) (clash12 (h.2.1 4 4) p7))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p7))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 1 2) p5) (fun p6 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 1 2) p5) (clash23 (h.2.2 2 2) p6) (fun p7 =>
      step (h.2.1 4 2) (fun p8 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash20 (h.1 1 1) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p9 =>
      step (h.1 4 4) (clash14 (h.2.1 4 0) p9) (fun p10 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash43 (h.2.1 4 1) p10) (clash34 (h.2.2 3 2) p7) (fun p11 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (miss (a := x 4 2 2) (s 4 2 2)) (clash32 (h.2.1 4 3) p11) (fun p12 =>
      step (h.1 1 2) (fun p13 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p13) (fun p14 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash30 (h.2.1 1 1) p14) (clash10 (h.2.1 1 2) p5) (fun p15 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p15) (miss (a := x 2 1 3) (s 2 1 3)) (clash23 (h.1 2 2) p6) (clash42 (h.2.2 3 3) p11) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p12))) (miss (a := x 4 3 4) (s 4 3 4))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash34 (h.2.2 3 2) p7) (clash04 (h.2.2 4 2) p4)) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 4 2) p4)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash14 (h.2.2 1 3) p6) (fun p8 =>
      step (h.1 4 0) (fun p9 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (fun p10 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p11) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p13) (clash12 (h.2.2 3 1) p11) (miss (a := x 2 3 2) (s 2 3 2)) (fun p14 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p11) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 3 3) p14) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash42 (h.2.2 4 2) p10) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p12))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p12 =>
      step (h.1 3 3) (fun p13 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p13) (clash13 (h.2.2 4 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p11)) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (clash34 (h.2.1 1 4) p11)))) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 0) (fun p9 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p10 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash32 (h.2.2 1 1) p10) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p11 =>
      step (h.2.1 4 4) (clash34 (h.2.2 0 4) p8) (clash24 (h.2.2 1 4) p11) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash13 (h.2.2 1 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (clash01 (h.2.1 3 4) p8)) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (clash32 (h.2.2 0 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash14 (h.2.2 1 3) p6) (fun p8 =>
      step (h.1 4 0) (fun p9 =>
      step (h.1 4 4) (clash04 (h.2.1 4 0) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash41 (h.2.2 4 1) p10) (miss (a := x 1 4 2) (s 1 4 2)) (clash14 (h.2.1 1 3) p6) (fun p11 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (fun p12 =>
      step (h.1 2 3) (fun p13 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p13) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p11)) (clash12 (h.2.2 3 1) p12) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p11))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 0) (fun p9 =>
      step (h.1 2 3) (clash03 (h.2.1 2 0) p9) (fun p10 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (clash21 (h.2.2 3 1) p10) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash31 (h.2.1 2 1) p10) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p13 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p9) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p13))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash34 (h.2.1 1 4) p11))) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (clash32 (h.2.2 0 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p8) (miss (a := x 1 4 2) (s 1 4 2)) (fun p9 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p6) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 4 0) (fun p11 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p8) (clash04 (h.2.2 3 2) p3) (fun p12 =>
      step (h.1 2 3) (fun p13 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p13) (miss (a := x 2 4 1) (s 2 4 1)) (fun p14 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 4 2) p14)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash12 (h.2.2 3 1) p8) (miss (a := x 2 3 2) (s 2 3 2)) (clash42 (h.2.2 3 3) p12) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p10))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p7))) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p6 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (fun p7 =>
      step (h.1 2 0) (fun p8 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p8) (miss (a := x 2 4 1) (s 2 4 1)) (fun p9 =>
      step (h.1 3 3) (fun p10 =>
      step (h.1 1 3) (clash31 (h.2.2 3 0) p10) (clash43 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (fun p12 =>
      step (h.1 1 1) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p12) (fun p14 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p10) (clash13 (h.2.2 4 1) p6) (miss (a := x 3 4 2) (s 3 4 2)) (clash24 (h.2.1 3 3) p14) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p12) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash32 (h.2.1 1 4) p11))) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.1 3 4) p7)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (clash32 (h.2.2 0 4) p7))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p8) (miss (a := x 1 4 2) (s 1 4 2)) (fun p9 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p6) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 4 0) (fun p11 =>
      step (h.1 4 4) (clash04 (h.2.1 4 0) p11) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p13) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (fun p14 =>
      step (h.1 2 0) (clash42 (h.2.2 0 0) p11) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p15 =>
      step (h.1 2 3) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p15) (fun p17 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p13) (miss (a := x 3 3 1) (s 3 3 1)) (fun p18 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash34 (h.2.2 3 2) p18) (clash04 (h.2.2 4 2) p4)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p3))) (clash12 (h.2.2 3 1) p8) (miss (a := x 2 3 2) (s 2 3 2)) (clash03 (h.2.1 2 3) p15) (miss (a := x 2 3 4) (s 2 3 4))) (clash40 (h.2.1 2 4) p14))) (clash43 (h.2.2 4 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p9) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p10))) (clash24 (h.2.1 1 4) p7)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3))) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (fun p6 =>
      step (h.1 2 0) (fun p7 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p7) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p9 =>
      step (h.1 1 3) (fun p10 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p10) (miss (a := x 1 1 1) (s 1 1 1)) (fun p11 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p11) (miss (a := x 1 2 3) (s 1 2 3)) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p13 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p13) (clash13 (h.2.2 1 2) p11) (miss (a := x 3 1 3) (s 3 1 3)) (clash01 (h.2.1 3 4) p6)) (clash12 (h.2.2 1 2) p11) (miss (a := x 2 1 3) (s 2 1 3)) (clash41 (h.2.1 2 4) p8))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash43 (h.2.1 1 1) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash21 (h.2.2 4 4) p8))) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (clash32 (h.2.2 0 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p7 =>
      step (h.2.2 1 3) (clash31 (h.2.1 0 3) p1) (clash41 (h.2.1 1 3) p6) (miss (a := x 2 1 3) (s 2 1 3)) (miss (a := x 3 1 3) (s 3 1 3)) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash12 (h.2.1 4 3) p8) (fun p9 =>
      step (h.1 1 2) (fun p10 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p10) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 4 0) (fun p12 =>
      step (h.1 2 0) (clash42 (h.2.2 0 0) p12) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (fun p13 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p15) (fun p16 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash31 (h.2.1 2 1) p16) (clash12 (h.2.2 1 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (fun p17 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p5) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p13) (fun p18 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p19 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p15) (clash14 (h.2.1 3 1) p19) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p6) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p17)))) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash24 (h.2.1 2 2) p14) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash02 (h.2.1 2 3) p13) (miss (a := x 2 2 4) (s 2 2 4))) (fun p13 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p14 =>
      step (h.1 2 3) (fun p15 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p15) (miss (a := x 2 4 1) (s 2 4 1)) (fun p16 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash42 (h.2.1 2 2) p16) (fun p17 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash13 (h.2.2 0 1) p5) (miss (a := x 3 0 2) (s 3 0 2)) (fun p18 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p14) (clash13 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (fun p19 =>
      step (h.1 3 2) (clash13 (h.2.2 2 0) p10) (miss (a := x 3 2 1) (s 3 2 1)) (fun p20 =>
      step (h.1 3 3) (clash23 (h.2.2 3 0) p15) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.1 3 2) p20) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p11)) (clash23 (h.2.2 2 3) p17) (miss (a := x 3 2 4) (s 3 2 4)))) (clash23 (h.2.2 0 4) p13)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash13 (h.2.1 2 1) p14) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 1 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p13))) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 0 3) (s 4 0 3)) (clash20 (h.2.1 4 4) p9))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p7) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p9)))) (clash41 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p7 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p8) (fun p9 =>
      step (h.1 1 2) (fun p10 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p10) (clash43 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 3 2) (clash13 (h.2.2 2 0) p10) (miss (a := x 3 2 1) (s 3 2 1)) (fun p12 =>
      step (h.1 3 3) (fun p13 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p13) (fun p14 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p4) (clash24 (h.2.2 3 1) p14) (clash14 (h.2.2 4 1) p7)) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.1 3 2) p12) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p11)) (clash23 (h.2.2 2 3) p8) (miss (a := x 3 2 4) (s 3 2 4)))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p9))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (fun p6 =>
      step (h.2.1 3 1) (clash13 (h.2.2 0 1) p5) (clash03 (h.2.2 1 1) p3) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 3 1) (s 3 3 1)) (fun p7 =>
      step (h.2.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 2 0) p4) (fun p8 =>
      step (h.1 1 3) (clash31 (h.2.2 3 0) p8) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p9 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p10 =>
      step (h.1 1 1) (fun p11 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p8) (fun p12 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.1 2 1) p12) (clash12 (h.2.2 2 2) p10) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p10) (clash23 (h.2.2 2 3) p13) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p10) (clash41 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash32 (h.2.1 1 4) p9))) (clash10 (h.1 3 4) p7))) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p6 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (fun p8 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p8) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 1 3) (fun p10 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p10) (miss (a := x 1 1 1) (s 1 1 1)) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (clash12 (h.2.2 1 2) p11) (miss (a := x 2 1 3) (s 2 1 3)) (fun p12 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (clash21 (h.2.1 3 2) p8) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p12))) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (clash43 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p9))) (clash23 (h.2.2 2 3) p7) (miss (a := x 3 2 4) (s 3 2 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.1 1 2) (clash32 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (fun p8 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash12 (h.2.2 2 2) p8) (fun p10 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (fun p11 =>
      step (h.1 3 2) (fun p12 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (fun p13 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p12) (fun p14 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p4) (clash24 (h.2.2 3 1) p11) (clash34 (h.2.2 4 1) p14)) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p8) (clash23 (h.2.2 2 3) p10) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 3 2) (s 2 3 2)) (clash23 (h.2.1 2 3) p10) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p7))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash34 (h.2.2 2 3) p7) (fun p9 =>
      step (h.1 1 2) (fun p10 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p10) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p11) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 2 0) (clash40 (h.2.1 2 0) p13) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p14 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p15 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p13) (clash12 (h.2.2 3 1) p11) (miss (a := x 2 3 2) (s 2 3 2)) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p17 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p13) (clash04 (h.2.1 3 1) p17) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p14)) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p14))) (miss (a := x 2 4 1) (s 2 4 1)) (clash24 (h.2.1 2 2) p8) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p12))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p9))) (clash32 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 4 3) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p8 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (miss (a := x 3 2 1) (s 3 2 1)) (clash13 (h.2.2 2 2) p8) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p11 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (clash23 (h.2.1 2 1) p11) (miss (a := x 2 3 2) (s 2 3 2)) (fun p12 =>
      step (h.2.1 4 3) (miss (a := x 4 0 3) (s 4 0 3)) (clash14 (h.2.2 1 3) p9) (clash34 (h.2.2 2 3) p10) (clash24 (h.2.2 3 3) p12) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 2 2) p8) (clash32 (h.2.2 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p7))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p6 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (miss (a := x 2 1 3) (s 2 1 3)) (clash32 (h.2.2 2 3) p6) (fun p7 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (clash02 (h.2.2 1 1) p3) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash24 (h.2.2 2 1) p8) (miss (a := x 4 2 2) (s 4 2 2)) (clash34 (h.2.2 2 3) p6) (fun p9 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p10 =>
      step (h.1 1 1) (fun p11 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p11) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p12) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p13 =>
      step (h.1 4 0) (fun p14 =>
      step (h.1 2 0) (clash42 (h.2.2 0 0) p14) (miss (a := x 2 0 1) (s 2 0 1)) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p15 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (fun p16 =>
      step (h.1 2 4) (fun p17 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p18 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p17) (clash04 (h.2.1 3 1) p18) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p15)) (miss (a := x 2 4 1) (s 2 4 1)) (clash14 (h.2.1 2 2) p16) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p13)) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p15))) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 0 3) (s 4 0 3)) (clash20 (h.2.1 4 4) p9))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p10) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p9))) (clash31 (h.1 2 3) p7) (miss (a := x 2 4 1) (s 2 4 1))) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 4 3) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case2603_partition : ∀ i j k, case2603_red i j k + case2603_blue i j k = 1 := by decide


def case2603_twice (i j k : Fin 5) : ℕ :=
  (([1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2603_degree_two : Lines case2603_twice 2 ∧ (∀ i j k, case2603_twice i j k ≤ 2 * case2603_blue i j k) ∧ (∀ i j k, case2603_twice i j k = 2 ↔ i = 0 ∧ j = 1 ∧ k = 3) := by unfold Lines; decide

-- Class data row 2611 (excluding the header)
def case2611_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2611_regular_red : Lines case2611_red 2 := by unfold Lines; decide

theorem case2611_no_red : ¬ ContainsLatin case2611_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash12 (h.2.1 1 1) p3) (miss (a := x 1 2 2) (s 1 2 2)) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p5 =>
      step (h.1 1 4) (fun p6 =>
      step (h.1 0 4) (clash10 (h.2.2 4 0) p6) (fun p7 =>
      step (h.1 0 3) (fun p8 =>
      step (h.1 1 0) (clash40 (h.2.1 1 0) p6) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (miss (a := x 2 3 1) (s 2 3 1)) (clash12 (h.2.2 3 2) p5) (miss (a := x 2 3 3) (s 2 3 3)) (fun p10 =>
      step (h.1 4 3) (clash04 (h.2.2 3 0) p8) (miss (a := x 4 3 1) (s 4 3 1)) (miss (a := x 4 3 2) (s 4 3 2)) (miss (a := x 4 3 3) (s 4 3 3)) (clash24 (h.2.2 3 4) p10)))) (clash43 (h.2.1 0 1) p7) (miss (a := x 0 3 2) (s 0 3 2)) (miss (a := x 0 3 3) (s 0 3 3)) (miss (a := x 0 3 4) (s 0 3 4))) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 1 4 1) (s 1 4 1)) (clash34 (h.2.1 1 2) p5) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash23 (h.2.1 1 3) p4) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 2) (s 1 1 2)) (miss (a := x 1 1 3) (s 1 1 3)) (clash01 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p4 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash21 (h.2.1 1 1) p4) (miss (a := x 1 1 2) (s 1 1 2)) (miss (a := x 1 1 3) (s 1 1 3)) (fun p5 =>
      step (h.1 1 4) (clash04 (h.2.1 1 0) p3) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash43 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p3) (miss (a := x 2 0 1) (s 2 0 1)) (fun p8 =>
      step (h.2.1 3 2) (clash23 (h.2.2 0 2) p8) (miss (a := x 3 1 2) (s 3 1 2)) (miss (a := x 3 2 2) (s 3 2 2)) (miss (a := x 3 3 2) (s 3 3 2)) (clash13 (h.2.2 4 2) p6)) (miss (a := x 2 0 3) (s 2 0 3)) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4)))) (miss (a := x 1 2 2) (s 1 2 2)) (clash01 (h.2.2 2 3) p2) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case2611_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2611_regular_blue : Lines case2611_blue 3 := by unfold Lines; decide

theorem case2611_no_blue : ¬ ContainsLatin case2611_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 2) (fun p5 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash21 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p6 =>
      step (h.2.1 4 4) (fun p7 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p9 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash21 (h.2.2 0 1) p9) (fun p10 =>
      step (h.1 1 1) (clash21 (h.2.1 1 0) p5) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p10) (fun p11 =>
      step (h.2.1 4 2) (clash42 (h.1 4 0) p7) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (fun p12 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p5) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p13) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p15) (clash03 (h.2.1 2 1) p9) (miss (a := x 2 3 2) (s 2 3 2)) (fun p16 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p13) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 3 3) p16) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash42 (h.2.2 4 2) p12) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p14))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p14 =>
      step (h.1 3 3) (fun p15 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p15) (clash13 (h.2.2 4 1) p14) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p13)) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (clash34 (h.2.1 1 4) p13)))) (miss (a := x 1 1 4) (s 1 1 4))) (clash31 (h.2.2 0 3) p8) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p8) (clash42 (h.2.2 0 4) p7)) (clash43 (h.2.2 0 4) p7)) (clash04 (h.1 4 1) p6) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 2 1) (s 1 2 1)) (fun p5 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (fun p6 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash32 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 1 2) p6) (clash12 (h.2.2 2 2) p5) (miss (a := x 2 3 2) (s 2 3 2)) (fun p8 =>
      step (h.2.1 4 2) (fun p9 =>
      step (h.2.1 4 4) (clash24 (h.1 4 0) p9) (clash24 (h.2.2 1 4) p7) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 4 2) p8)))) (clash13 (h.2.2 2 2) p5) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 2) (fun p5 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash21 (h.2.1 1 0) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p6 =>
      step (h.1 4 4) (clash14 (h.2.1 4 0) p6) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash42 (h.2.1 4 1) p7) (miss (a := x 4 2 2) (s 4 2 2)) (fun p8 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p5) (miss (a := x 2 2 1) (s 2 2 1)) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p1) (clash21 (h.2.1 2 2) p9) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 4) (fun p11 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p11) (fun p12 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p5) (clash21 (h.2.2 3 1) p12) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p13 =>
      step (h.2.2 4 4) (clash24 (h.2.1 0 4) p2) (clash34 (h.2.1 1 4) p13) (clash14 (h.2.1 2 4) p10) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p10))) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash04 (h.2.2 2 4) p2)) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 2 1) (s 1 2 1)) (fun p5 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (fun p6 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash23 (h.2.2 1 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (fun p7 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p8 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p9 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p9) (miss (a := x 2 0 2) (s 2 0 2)) (clash32 (h.2.2 0 3) p8) (fun p10 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p10) (clash34 (h.2.2 1 4) p7) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash20 (h.2.1 1 2) p5) (clash31 (h.2.2 0 3) p8) (miss (a := x 1 0 4) (s 1 0 4))) (clash10 (h.2.1 3 4) p7))) (clash12 (h.2.2 2 2) p5) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 4 2) p4)) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p6 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (miss (a := x 4 2 2) (s 4 2 2)) (fun p8 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (fun p9 =>
      step (h.2.1 1 2) (clash41 (h.2.2 0 2) p7) (clash02 (h.1 1 1) p5) (clash31 (h.2.2 2 2) p9) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 4 2) (s 1 4 2))) (clash43 (h.2.2 2 3) p8) (miss (a := x 3 2 4) (s 3 2 4))) (clash12 (h.2.1 4 4) p6)) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p6))) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.2.1 3 2) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 1 2) p5) (fun p6 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 1 2) p5) (clash32 (h.2.2 2 2) p6) (miss (a := x 2 3 2) (s 2 3 2)) (fun p7 =>
      step (h.2.1 4 2) (fun p8 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash20 (h.1 1 1) p5) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p9 =>
      step (h.1 4 4) (clash14 (h.2.1 4 0) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash41 (h.2.2 4 1) p10) (miss (a := x 1 4 2) (s 1 4 2)) (fun p11 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p13) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (fun p14 =>
      step (h.1 1 3) (fun p15 =>
      step (h.1 1 2) (clash32 (h.2.1 1 0) p15) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p16 =>
      step (h.2.1 4 4) (clash24 (h.1 4 0) p8) (clash04 (h.1 4 1) p9) (clash14 (h.2.2 2 4) p16) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash03 (h.2.1 1 1) p12) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p14))) (clash43 (h.2.2 4 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p11) (miss (a := x 3 4 4) (s 3 4 4))) (clash10 (h.2.1 1 2) p5) (clash40 (h.2.1 1 3) p11) (miss (a := x 1 0 4) (s 1 0 4))) (clash01 (h.2.2 4 4) p4)) (clash24 (h.2.2 4 2) p7) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 4 2) p7))) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 4 2) (s 3 4 2))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (fun p8 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash30 (h.2.1 1 1) p6) (clash41 (h.2.2 0 2) p8) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p6) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p9) (fun p10 =>
      step (h.2.2 2 4) (clash14 (h.1 0 2) p2) (clash42 (h.2.1 1 4) p10) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 3 2 4) (s 3 2 4)) (clash12 (h.2.1 4 4) p7))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p7))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 1 2) p5) (fun p6 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (clash23 (h.2.2 2 2) p6) (fun p7 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash20 (h.2.1 3 3) p7) (fun p8 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash32 (h.2.2 1 1) p9) (clash12 (h.2.2 1 2) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p10 =>
      step (h.1 2 4) (fun p11 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p11) (clash14 (h.2.1 3 1) p9) (miss (a := x 3 4 2) (s 3 4 2)) (clash24 (h.2.1 3 3) p7) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p10))) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 1 3) (s 3 1 3)) (clash01 (h.2.1 3 4) p8))) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 4 2) p4)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash14 (h.2.2 1 3) p6) (fun p8 =>
      step (h.1 4 0) (fun p9 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (fun p10 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p11) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p13) (clash12 (h.2.2 3 1) p11) (miss (a := x 2 3 2) (s 2 3 2)) (fun p14 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p11) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 3 3) p14) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash42 (h.2.2 4 2) p10) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p12))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p12 =>
      step (h.1 3 3) (fun p13 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p13) (clash13 (h.2.2 4 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p11)) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p4) (clash34 (h.2.1 1 4) p11)))) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p9 =>
      step (h.1 3 0) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p9) (clash13 (h.2.2 1 2) p6) (miss (a := x 3 1 3) (s 3 1 3)) (fun p11 =>
      step (h.1 3 3) (clash03 (h.2.1 3 0) p10) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.1 3 4) p11))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p8)) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p1) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash14 (h.2.2 1 3) p6) (fun p8 =>
      step (h.1 4 0) (fun p9 =>
      step (h.1 4 4) (clash04 (h.2.1 4 0) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash41 (h.2.2 4 1) p10) (miss (a := x 1 4 2) (s 1 4 2)) (clash14 (h.2.1 1 3) p6) (fun p11 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (fun p12 =>
      step (h.1 2 3) (fun p13 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p13) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p11)) (clash12 (h.2.2 3 1) p12) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p11))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p9 =>
      step (h.1 2 3) (fun p10 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p10) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p8)) (clash13 (h.2.1 2 1) p9) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 1 2) p6) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p8) (miss (a := x 1 4 2) (s 1 4 2)) (fun p9 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p6) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 4 0) (fun p11 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p8) (clash04 (h.2.2 3 2) p3) (fun p12 =>
      step (h.1 2 3) (fun p13 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p13) (miss (a := x 2 4 1) (s 2 4 1)) (fun p14 =>
      step (h.2.1 4 2) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 4 2) p14)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash12 (h.2.2 3 1) p8) (miss (a := x 2 3 2) (s 2 3 2)) (clash42 (h.2.2 3 3) p12) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p10))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p7))) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p6 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p7 =>
      step (h.1 3 0) (fun p8 =>
      step (h.1 3 3) (clash03 (h.2.1 3 0) p8) (miss (a := x 3 3 1) (s 3 3 1)) (clash03 (h.2.2 3 2) p3) (miss (a := x 3 3 3) (s 3 3 3)) (fun p9 =>
      step (h.1 1 3) (fun p10 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p10) (miss (a := x 1 1 1) (s 1 1 1)) (fun p11 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p11) (miss (a := x 1 2 3) (s 1 2 3)) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p13 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p13) (clash13 (h.2.2 1 2) p11) (miss (a := x 3 1 3) (s 3 1 3)) (clash31 (h.2.1 3 4) p9)) (clash12 (h.2.2 1 2) p11) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p7))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash43 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p9))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p7))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p8) (miss (a := x 1 4 2) (s 1 4 2)) (fun p9 =>
      step (h.1 4 1) (clash14 (h.2.2 1 0) p6) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 4 0) (fun p11 =>
      step (h.1 4 4) (clash04 (h.2.1 4 0) p11) (fun p12 =>
      step (h.1 3 4) (fun p13 =>
      step (h.1 2 4) (clash32 (h.2.2 4 0) p13) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (fun p15 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (miss (a := x 2 2 1) (s 2 2 1)) (fun p16 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p17 =>
      step (h.1 2 3) (fun p18 =>
      step (h.1 3 0) (clash43 (h.2.2 0 0) p11) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p15) (fun p19 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p17) (fun p20 =>
      step (h.1 3 3) (clash43 (h.2.1 3 0) p13) (miss (a := x 3 3 1) (s 3 3 1)) (clash13 (h.2.1 3 2) p20) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p3)) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p10))) (clash12 (h.2.2 3 1) p8) (miss (a := x 2 3 2) (s 2 3 2)) (clash03 (h.2.1 2 3) p15) (miss (a := x 2 3 4) (s 2 3 4))) (clash21 (h.2.1 2 2) p16) (miss (a := x 2 1 3) (s 2 1 3)) (clash42 (h.2.2 1 4) p10)) (clash02 (h.2.1 2 3) p15) (miss (a := x 2 2 4) (s 2 2 4))) (clash40 (h.2.1 2 4) p14))) (clash43 (h.2.2 4 1) p12) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p9) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 0 1) (s 4 0 1)) (clash14 (h.2.2 0 2) p5) (miss (a := x 4 0 3) (s 4 0 3)) (clash10 (h.2.1 4 4) p10))) (clash24 (h.2.1 1 4) p7)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3))) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p6 =>
      step (h.1 2 4) (fun p7 =>
      step (h.1 3 0) (fun p8 =>
      step (h.1 3 3) (clash03 (h.2.1 3 0) p8) (miss (a := x 3 3 1) (s 3 3 1)) (fun p9 =>
      step (h.1 4 0) (clash34 (h.2.2 0 0) p8) (miss (a := x 4 0 1) (s 4 0 1)) (fun p10 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p7) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash41 (h.2.2 4 1) p11) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (fun p12 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (fun p13 =>
      step (h.1 1 1) (fun p14 =>
      step (h.2.1 4 0) (clash34 (h.2.2 0 0) p8) (clash14 (h.2.2 1 0) p14) (miss (a := x 4 2 0) (s 4 2 0)) (miss (a := x 4 3 0) (s 4 3 0)) (clash24 (h.2.2 4 0) p7)) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p13) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p12))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 0 3) (s 4 0 3)) (clash24 (h.2.2 0 4) p6)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p3)) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p6)) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p7 =>
      step (h.2.2 1 3) (clash31 (h.2.1 0 3) p1) (clash41 (h.2.1 1 3) p6) (miss (a := x 2 1 3) (s 2 1 3)) (miss (a := x 3 1 3) (s 3 1 3)) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash12 (h.2.1 4 3) p8) (fun p9 =>
      step (h.1 1 2) (fun p10 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p10) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 4 0) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p13 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p10) (miss (a := x 2 2 1) (s 2 2 1)) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p15) (fun p16 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash31 (h.2.1 2 1) p16) (clash12 (h.2.2 1 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (fun p17 =>
      step (h.1 3 0) (clash43 (h.2.2 0 0) p12) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash23 (h.2.2 0 3) p13) (fun p18 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p19 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p15) (clash14 (h.2.1 3 1) p19) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p6) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p17)))) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash24 (h.2.1 2 2) p14) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash02 (h.2.1 2 3) p13) (miss (a := x 2 2 4) (s 2 2 4))) (fun p13 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p14 =>
      step (h.1 2 3) (fun p15 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p15) (miss (a := x 2 4 1) (s 2 4 1)) (fun p16 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p10) (miss (a := x 2 2 1) (s 2 2 1)) (clash42 (h.2.1 2 2) p16) (fun p17 =>
      step (h.1 3 0) (clash43 (h.2.2 0 0) p12) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (fun p18 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash23 (h.2.2 1 1) p14) (clash13 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (fun p19 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p4) (fun p20 =>
      step (h.1 3 3) (clash23 (h.2.2 3 0) p15) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.1 3 2) p20) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p11)) (clash23 (h.2.2 2 3) p17) (miss (a := x 3 2 4) (s 3 2 4)))) (clash23 (h.2.2 0 4) p13)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash13 (h.2.1 2 1) p14) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.2 1 2) p7) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p13))) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 0 3) (s 4 0 3)) (clash20 (h.2.1 4 4) p9))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p7) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p9)))) (clash41 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p7 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p8 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p4) (fun p9 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p8) (fun p10 =>
      step (h.1 1 2) (fun p11 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p11) (clash43 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p12 =>
      step (h.1 3 3) (fun p13 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p13) (fun p14 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p4) (clash24 (h.2.2 3 1) p14) (clash14 (h.2.2 4 1) p7)) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 1) (s 3 3 1)) (clash23 (h.2.1 3 2) p9) (miss (a := x 3 3 3) (s 3 3 3)) (clash13 (h.2.2 3 4) p12))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p10))) (clash23 (h.2.2 2 3) p8) (miss (a := x 3 2 4) (s 3 2 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (fun p6 =>
      step (h.2.1 2 1) (clash12 (h.2.2 0 1) p5) (clash02 (h.2.2 1 1) p3) (miss (a := x 2 2 1) (s 2 2 1)) (fun p7 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash24 (h.2.2 3 1) p7) (fun p8 =>
      step (h.2.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 2 0) p4) (clash10 (h.1 2 3) p7) (fun p9 =>
      step (h.2.2 4 2) (clash04 (h.2.1 0 2) p0) (miss (a := x 1 4 2) (s 1 4 2)) (clash02 (h.1 2 4) p9) (miss (a := x 3 4 2) (s 3 4 2)) (clash34 (h.2.1 4 2) p8))) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 2 4 1) (s 2 4 1))) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p6 =>
      step (h.2.1 2 3) (clash12 (h.2.2 0 3) p5) (miss (a := x 2 1 3) (s 2 1 3)) (fun p7 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 1 1) p3) (fun p8 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash34 (h.2.2 2 1) p8) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p7) (fun p9 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p10 =>
      step (h.1 1 1) (fun p11 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p11) (clash43 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p12 =>
      step (h.1 4 0) (fun p13 =>
      step (h.1 3 0) (clash43 (h.2.2 0 0) p13) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 3 0 2) (s 3 0 2)) (clash13 (h.2.2 0 3) p5) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p15 =>
      step (h.1 2 3) (fun p16 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p16) (miss (a := x 2 4 1) (s 2 4 1)) (fun p17 =>
      step (h.1 4 4) (clash04 (h.2.1 4 0) p13) (clash14 (h.2.2 4 1) p6) (clash24 (h.2.2 4 2) p17) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash03 (h.2.1 2 1) p15) (miss (a := x 2 3 2) (s 2 3 2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (clash32 (h.2.2 0 4) p14))) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 0 3) (s 4 0 3)) (clash20 (h.2.1 4 4) p9))) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p10) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p9))) (miss (a := x 3 3 1) (s 3 3 1)) (clash13 (h.2.2 4 1) p6)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 4 3) (s 2 4 3))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.1 1 2) (clash32 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (fun p8 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p4) (clash13 (h.2.2 2 2) p8) (fun p10 =>
      step (h.1 2 2) (fun p11 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p11) (miss (a := x 2 4 1) (s 2 4 1)) (fun p12 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (fun p13 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash34 (h.2.2 3 2) p13) (clash24 (h.2.2 4 2) p12)) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 3 4) p1)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p8) (clash32 (h.2.2 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p7))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash34 (h.2.2 2 3) p7) (fun p8 =>
      step (h.1 1 2) (fun p9 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p10) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p11 =>
      step (h.1 2 2) (clash12 (h.2.2 2 0) p9) (miss (a := x 2 2 1) (s 2 2 1)) (fun p12 =>
      step (h.1 2 4) (fun p13 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p13) (clash12 (h.2.2 3 1) p10) (miss (a := x 2 3 2) (s 2 3 2)) (fun p14 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p13) (fun p15 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p4) (clash14 (h.2.2 3 1) p10) (clash34 (h.2.2 4 1) p15)) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash24 (h.2.1 2 2) p12) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p11)) (clash32 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4)))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p8))) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 4 3) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p8 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p8) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p10) (fun p11 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (clash02 (h.2.2 1 1) p3) (fun p12 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (clash23 (h.2.2 1 2) p12) (miss (a := x 3 1 3) (s 3 1 3)) (fun p15 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p16 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p14) (clash24 (h.2.1 3 1) p16) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 2 2) p8) (clash23 (h.2.2 2 3) p10) (miss (a := x 3 2 4) (s 3 2 4)))) (miss (a := x 2 4 1) (s 2 4 1)) (clash14 (h.2.1 2 2) p12) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (miss (a := x 2 3 2) (s 2 3 2)) (clash23 (h.2.1 2 3) p10) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 1 3) (s 2 1 3)) (clash01 (h.2.1 2 4) p11))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p7))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p6 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash21 (h.2.2 2 2) p7) (miss (a := x 1 2 3) (s 1 2 3)) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p9 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 1 1) p3) (clash31 (h.1 3 2) p6) (miss (a := x 3 3 1) (s 3 3 1)) (clash13 (h.2.2 4 1) p9)) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p8))) (clash32 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 3 3) (s 3 3 3)) (clash03 (h.2.2 4 3) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case2611_partition : ∀ i j k, case2611_red i j k + case2611_blue i j k = 1 := by decide


def case2611_twice (i j k : Fin 5) : ℕ :=
  (([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2611_degree_two : Lines case2611_twice 2 ∧ (∀ i j k, case2611_twice i j k ≤ 2 * case2611_blue i j k) ∧ (∀ i j k, case2611_twice i j k = 2 ↔ i = 3 ∧ j = 2 ∧ k = 1) := by unfold Lines; decide

-- Class data row 2616 (excluding the header)
def case2616_red (i j k : Fin 5) : ℕ :=
  (([0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2616_regular_red : Lines case2616_red 2 := by unfold Lines; decide

theorem case2616_no_red : ¬ ContainsLatin case2616_red := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (miss (a := x 0 0 0) (s 0 0 0)) (miss (a := x 0 0 1) (s 0 0 1)) (miss (a := x 0 0 2) (s 0 0 2)) (fun p0 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (fun p1 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (clash21 (h.2.1 0 2) p1) (miss (a := x 0 1 3) (s 0 1 3)) (fun p2 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash12 (h.2.1 1 1) p3) (miss (a := x 1 2 2) (s 1 2 2)) (fun p4 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (fun p5 =>
      step (h.1 1 4) (fun p6 =>
      step (h.1 0 4) (clash10 (h.2.2 4 0) p6) (fun p7 =>
      step (h.2.1 2 1) (miss (a := x 2 0 1) (s 2 0 1)) (clash12 (h.2.2 1 1) p3) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 2 3 1) (s 2 3 1)) (clash02 (h.2.2 4 1) p7)) (miss (a := x 0 4 2) (s 0 4 2)) (miss (a := x 0 4 3) (s 0 4 3)) (miss (a := x 0 4 4) (s 0 4 4))) (miss (a := x 1 4 1) (s 1 4 1)) (clash34 (h.2.1 1 2) p5) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4))) (clash23 (h.2.1 1 3) p4) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 1 2) (s 1 1 2)) (miss (a := x 1 1 3) (s 1 1 3)) (clash01 (h.2.2 1 4) p2))) (clash02 (h.2.1 0 3) p0) (miss (a := x 0 2 4) (s 0 2 4))) (fun p0 =>
      step (h.1 0 1) (miss (a := x 0 1 0) (s 0 1 0)) (miss (a := x 0 1 1) (s 0 1 1)) (fun p1 =>
      step (h.1 0 2) (miss (a := x 0 2 0) (s 0 2 0)) (miss (a := x 0 2 1) (s 0 2 1)) (clash12 (h.2.1 0 2) p1) (fun p2 =>
      step (h.1 1 0) (fun p3 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p4 =>
      step (h.1 1 1) (miss (a := x 1 1 0) (s 1 1 0)) (clash21 (h.2.1 1 1) p4) (miss (a := x 1 1 2) (s 1 1 2)) (miss (a := x 1 1 3) (s 1 1 3)) (fun p5 =>
      step (h.1 1 4) (clash04 (h.2.1 1 0) p3) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.1 1 3) (miss (a := x 1 3 0) (s 1 3 0)) (miss (a := x 1 3 1) (s 1 3 1)) (clash43 (h.2.1 1 2) p6) (fun p7 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p3) (miss (a := x 2 0 1) (s 2 0 1)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (fun p9 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (miss (a := x 2 3 1) (s 2 3 1)) (miss (a := x 2 3 2) (s 2 3 2)) (clash12 (h.2.2 3 3) p7) (fun p10 =>
      step (h.1 2 2) (fun p11 =>
      step (h.1 2 4) (miss (a := x 2 4 0) (s 2 4 0)) (clash14 (h.2.1 2 1) p9) (miss (a := x 2 4 2) (s 2 4 2)) (fun p12 =>
      step (h.1 3 2) (clash23 (h.2.2 2 0) p11) (miss (a := x 3 2 1) (s 3 2 1)) (miss (a := x 3 2 2) (s 3 2 2)) (miss (a := x 3 2 3) (s 3 2 3)) (fun p13 =>
      step (h.1 3 4) (miss (a := x 3 4 0) (s 3 4 0)) (miss (a := x 3 4 1) (s 3 4 1)) (clash13 (h.2.2 4 2) p6) (miss (a := x 3 4 3) (s 3 4 3)) (clash24 (h.2.1 3 4) p13))) (miss (a := x 2 4 4) (s 2 4 4))) (miss (a := x 2 2 1) (s 2 2 1)) (miss (a := x 2 2 2) (s 2 2 2)) (miss (a := x 2 2 3) (s 2 2 3)) (clash32 (h.2.1 2 4) p10))) (clash02 (h.2.2 1 2) p1) (miss (a := x 2 1 3) (s 2 1 3)) (miss (a := x 2 1 4) (s 2 1 4))) (miss (a := x 2 0 3) (s 2 0 3)) (miss (a := x 2 0 4) (s 2 0 4))) (miss (a := x 1 3 4) (s 1 3 4))) (miss (a := x 1 4 3) (s 1 4 3)) (miss (a := x 1 4 4) (s 1 4 4)))) (miss (a := x 1 2 2) (s 1 2 2)) (clash01 (h.2.2 2 3) p2) (miss (a := x 1 2 4) (s 1 2 4))) (miss (a := x 1 0 1) (s 1 0 1)) (miss (a := x 1 0 2) (s 1 0 2)) (miss (a := x 1 0 3) (s 1 0 3)) (clash01 (h.2.2 0 4) p0)) (miss (a := x 0 2 4) (s 0 2 4))) (miss (a := x 0 1 3) (s 0 1 3)) (clash01 (h.2.1 0 4) p0))

def case2616_blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2616_regular_blue : Lines case2616_blue 3 := by unfold Lines; decide

theorem case2616_no_blue : ¬ ContainsLatin case2616_blue := by
  rintro ⟨x, h, s⟩
  exact
      step (h.1 0 0) (fun p0 =>
      step (h.1 0 1) (clash01 (h.2.1 0 0) p0) (fun p1 =>
      step (h.1 0 2) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 0 1) p1) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 2) (fun p5 =>
      step (h.1 4 2) (clash14 (h.2.2 2 0) p5) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p6 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash20 (h.2.1 4 3) p6) (fun p7 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (fun p8 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash01 (h.2.1 3 2) p8) (miss (a := x 3 1 3) (s 3 1 3)) (fun p9 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.2 2 1) p10) (fun p11 =>
      step (h.1 3 4) (fun p12 =>
      step (h.2.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 1 0) (s 4 1 0)) (clash14 (h.2.2 2 0) p5) (miss (a := x 4 3 0) (s 4 3 0)) (clash34 (h.2.2 4 0) p12)) (clash24 (h.2.1 3 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (clash42 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.1 3 2) p8) (clash43 (h.2.2 2 3) p6) (miss (a := x 3 2 4) (s 3 2 4)))) (miss (a := x 3 0 3) (s 3 0 3)) (clash43 (h.2.2 0 4) p7))) (clash04 (h.2.2 2 4) p2)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p5 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 1 2) (s 2 1 2)) (clash12 (h.2.2 2 2) p5) (clash02 (h.2.2 3 2) p3) (fun p6 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash43 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (fun p8 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (fun p9 =>
      step (h.2.1 2 4) (fun p10 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p10) (clash24 (h.1 4 1) p7) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4))) (clash32 (h.2.2 1 4) p8) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 2 3 4) (s 2 3 4)) (clash24 (h.1 2 4) p6)) (miss (a := x 3 0 3) (s 3 0 3)) (clash10 (h.2.1 3 4) p8))) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 4 2) p6))) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 2) (fun p5 =>
      step (h.1 4 2) (clash14 (h.2.2 2 0) p5) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p6 =>
      step (h.1 4 0) (clash04 (h.2.2 0 0) p0) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash20 (h.2.1 4 3) p6) (fun p7 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (fun p8 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (clash01 (h.2.1 3 2) p8) (miss (a := x 3 1 3) (s 3 1 3)) (fun p9 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.2 2 1) p10) (fun p11 =>
      step (h.1 3 3) (fun p12 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p12) (fun p13 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p5) (clash21 (h.2.2 3 1) p13) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p14 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash30 (h.2.1 2 1) p13) (miss (a := x 2 0 2) (s 2 0 2)) (fun p15 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p16 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p16) (miss (a := x 1 4 2) (s 1 4 2)) (fun p17 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p12) (clash24 (h.2.1 3 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p17) (miss (a := x 3 4 4) (s 3 4 4))) (clash34 (h.2.1 1 4) p14)) (clash31 (h.2.2 0 2) p8) (clash21 (h.2.2 0 3) p15) (miss (a := x 1 0 4) (s 1 0 4))) (clash42 (h.2.2 0 4) p7))) (clash23 (h.2.1 2 2) p11) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p3) (clash13 (h.2.1 3 4) p9)) (clash42 (h.2.2 2 3) p6) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.1 3 2) p8) (clash43 (h.2.2 2 3) p6) (miss (a := x 3 2 4) (s 3 2 4)))) (miss (a := x 3 0 3) (s 3 0 3)) (clash43 (h.2.2 0 4) p7))) (clash04 (h.2.2 2 4) p2)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p5 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 1 2) (s 2 1 2)) (clash12 (h.2.2 2 2) p5) (fun p6 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (fun p7 =>
      step (h.1 4 4) (fun p8 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash20 (h.1 1 2) p5) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 3 2 0) (s 3 2 0)) (clash42 (h.2.1 4 0) p8)) (clash34 (h.2.1 4 1) p7) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash24 (h.2.2 3 2) p6) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (clash02 (h.2.2 4 2) p4)) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p5) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (fun p6 =>
      step (h.2.2 2 0) (clash02 (h.2.1 0 0) p0) (clash12 (h.2.1 1 0) p5) (miss (a := x 2 2 0) (s 2 2 0)) (miss (a := x 3 2 0) (s 3 2 0)) (fun p7 =>
      step (h.2.1 4 4) (fun p8 =>
      step (h.1 3 0) (clash03 (h.2.2 0 0) p0) (miss (a := x 3 0 1) (s 3 0 1)) (fun p9 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p10 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (clash02 (h.2.1 3 2) p9) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (fun p12 =>
      step (h.2.1 1 2) (clash31 (h.2.2 0 2) p9) (clash02 (h.1 1 1) p5) (clash21 (h.2.2 2 2) p12) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 4 2) (s 1 4 2))) (clash32 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 2 4) (s 3 2 4))) (clash01 (h.2.1 3 2) p9) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p6)) (miss (a := x 3 0 3) (s 3 0 3)) (clash43 (h.2.2 0 4) p8)) (clash24 (h.2.2 1 4) p6) (clash04 (h.1 4 2) p7) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4))))) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 1 2) p5) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (fun p6 =>
      step (h.1 2 4) (fun p7 =>
      step (h.2.2 1 0) (clash01 (h.2.1 0 0) p0) (clash20 (h.1 1 1) p5) (clash41 (h.2.1 2 0) p7) (miss (a := x 3 1 0) (s 3 1 0)) (miss (a := x 4 1 0) (s 4 1 0))) (miss (a := x 2 4 1) (s 2 4 1)) (clash42 (h.2.2 4 2) p6) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p5) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (fun p7 =>
      step (h.1 2 4) (fun p8 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p8) (clash12 (h.2.2 3 1) p6) (fun p9 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p2) (clash32 (h.2.1 2 2) p9) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (fun p11 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (fun p12 =>
      step (h.1 1 2) (clash12 (h.2.1 1 0) p5) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p12) (miss (a := x 1 2 3) (s 1 2 3)) (fun p13 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p3) (clash24 (h.2.1 1 4) p13) (clash14 (h.2.1 2 4) p7) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash23 (h.2.2 2 3) p10) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p10) (clash10 (h.2.1 2 4) p7)) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p7))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 1 1) (s 1 1 1)) (fun p5 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 1 2) p5) (miss (a := x 4 2 2) (s 4 2 2)) (fun p6 =>
      step (h.2.1 2 2) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 1 2) (s 2 1 2)) (fun p7 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (clash03 (h.2.2 2 1) p2) (clash23 (h.2.2 2 2) p7) (fun p8 =>
      step (h.2.2 3 3) (clash13 (h.2.1 0 3) p1) (miss (a := x 1 3 3) (s 1 3 3)) (miss (a := x 2 3 3) (s 2 3 3)) (clash23 (h.2.1 3 3) p8) (clash23 (h.1 4 3) p6)) (miss (a := x 3 2 4) (s 3 2 4))) (clash42 (h.2.2 3 2) p6) (clash02 (h.2.2 4 2) p4)) (clash04 (h.2.2 4 2) p4)) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 1) (fun p1 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p1) (clash02 (h.2.1 0 1) p0) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash12 (h.2.2 1 3) p6) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (fun p9 =>
      step (h.1 4 2) (clash14 (h.2.2 2 0) p7) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p10 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (fun p11 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (clash41 (h.2.2 3 1) p11) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p12 =>
      step (h.2.2 4 4) (clash24 (h.2.1 0 4) p2) (clash34 (h.2.1 1 4) p12) (clash14 (h.2.1 2 4) p8) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash04 (h.2.2 3 2) p3) (clash23 (h.2.1 4 3) p10) (miss (a := x 4 3 4) (s 4 3 4))) (clash04 (h.2.2 2 4) p2)) (clash10 (h.2.1 2 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (fun p9 =>
      step (h.1 4 0) (fun p10 =>
      step (h.1 3 0) (clash43 (h.2.2 0 0) p10) (miss (a := x 3 0 1) (s 3 0 1)) (fun p11 =>
      step (h.1 4 2) (clash14 (h.2.2 2 0) p7) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p12 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p13 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.2 2 1) p13) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p15) (clash24 (h.2.1 3 1) p13) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p4) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 2 4 1) (s 2 4 1)) (clash24 (h.2.1 2 2) p14) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p8)) (clash12 (h.2.1 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.1 3 2) p11) (clash43 (h.2.2 2 3) p12) (miss (a := x 3 2 4) (s 3 2 4))) (clash04 (h.2.2 2 4) p2)) (miss (a := x 3 0 3) (s 3 0 3)) (clash23 (h.2.2 0 4) p8)) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p5) (clash24 (h.2.2 0 4) p8)) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash12 (h.2.2 1 3) p6) (fun p8 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (fun p9 =>
      step (h.1 2 4) (fun p10 =>
      step (h.1 4 2) (clash14 (h.2.2 2 0) p7) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p11 =>
      step (h.1 4 4) (clash24 (h.2.2 4 0) p10) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash41 (h.2.2 4 1) p12) (miss (a := x 1 4 2) (s 1 4 2)) (clash14 (h.2.1 1 3) p6) (fun p13 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (fun p14 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p10) (clash12 (h.2.2 3 1) p14) (fun p15 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash43 (h.2.1 4 1) p12) (clash24 (h.2.2 3 2) p15) (clash04 (h.2.2 3 3) p3) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p13))) (clash04 (h.2.2 4 2) p4) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash04 (h.2.2 2 4) p2)) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash14 (h.2.1 2 4) p8)) (clash10 (h.2.1 2 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 2) (fun p7 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p1) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (fun p9 =>
      step (h.1 2 4) (fun p10 =>
      step (h.1 4 0) (fun p11 =>
      step (h.1 3 0) (clash43 (h.2.2 0 0) p11) (miss (a := x 3 0 1) (s 3 0 1)) (fun p12 =>
      step (h.1 4 2) (clash14 (h.2.2 2 0) p7) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p13 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p14 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.2 2 1) p14) (fun p15 =>
      step (h.1 2 3) (clash43 (h.2.1 2 0) p10) (fun p16 =>
      step (h.1 1 3) (clash23 (h.2.1 1 0) p7) (clash21 (h.2.2 3 1) p16) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p17 =>
      step (h.2.2 4 4) (clash24 (h.2.1 0 4) p2) (clash34 (h.2.1 1 4) p17) (clash04 (h.2.1 2 4) p8) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash23 (h.2.1 2 2) p15) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash12 (h.2.1 2 3) p9) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.1 3 2) p12) (clash43 (h.2.2 2 3) p13) (miss (a := x 3 2 4) (s 3 2 4))) (clash04 (h.2.2 2 4) p2)) (miss (a := x 3 0 3) (s 3 0 3)) (clash23 (h.2.2 0 4) p8)) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 0 3) p5) (clash24 (h.2.2 0 4) p8)) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p8)) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p6) (miss (a := x 1 2 3) (s 1 2 3)) (clash01 (h.2.2 2 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p8) (miss (a := x 1 4 2) (s 1 4 2)) (fun p9 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p6) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (fun p11 =>
      step (h.1 2 3) (fun p12 =>
      step (h.1 2 4) (clash34 (h.2.1 2 0) p12) (miss (a := x 2 4 1) (s 2 4 1)) (fun p13 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p14 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p2) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (fun p15 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash14 (h.2.2 3 1) p8) (clash04 (h.2.2 3 2) p3) (clash23 (h.2.1 4 3) p15) (miss (a := x 4 3 4) (s 4 3 4))) (clash14 (h.2.2 2 4) p7)) (clash42 (h.2.1 2 2) p13) (clash02 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash12 (h.2.2 3 1) p8) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash10 (h.2.1 2 4) p10))) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p7))) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p6 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p7 =>
      step (h.1 2 1) (fun p8 =>
      step (h.1 1 1) (clash21 (h.2.2 1 0) p8) (miss (a := x 1 1 1) (s 1 1 1)) (fun p9 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p9) (miss (a := x 1 2 3) (s 1 2 3)) (fun p10 =>
      step (h.1 1 3) (fun p11 =>
      step (h.1 2 3) (clash13 (h.2.1 2 0) p8) (fun p12 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p8) (miss (a := x 2 4 1) (s 2 4 1)) (fun p13 =>
      step (h.2.1 4 2) (miss (a := x 4 0 2) (s 4 0 2)) (clash14 (h.2.2 1 2) p9) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash24 (h.2.2 4 2) p13)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash43 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p10))) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p7))) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (clash01 (h.2.2 0 1) p0) (fun p5 =>
      step (h.1 1 1) (fun p6 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p2) (miss (a := x 1 2 1) (s 1 2 1)) (clash02 (h.2.1 1 2) p5) (miss (a := x 1 2 3) (s 1 2 3)) (fun p7 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p6) (fun p8 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash34 (h.2.1 1 1) p8) (miss (a := x 1 4 2) (s 1 4 2)) (fun p9 =>
      step (h.1 2 1) (clash12 (h.2.2 1 0) p6) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (fun p10 =>
      step (h.2.2 4 4) (clash34 (h.2.1 0 4) p3) (clash24 (h.2.1 1 4) p7) (clash14 (h.2.1 2 4) p10) (miss (a := x 3 4 4) (s 3 4 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash24 (h.2.1 1 4) p7)) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3))) (miss (a := x 1 1 1) (s 1 1 1)) (clash01 (h.2.1 1 2) p5) (clash01 (h.2.2 1 3) p1) (miss (a := x 1 1 4) (s 1 1 4))) (fun p5 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (clash12 (h.2.2 0 3) p5) (fun p6 =>
      step (h.1 2 1) (fun p7 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p7) (miss (a := x 2 4 1) (s 2 4 1)) (clash02 (h.2.2 4 2) p4) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6)) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (clash03 (h.2.1 0 2) p0) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (clash34 (h.2.1 0 3) p1) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p7 =>
      step (h.2.1 2 1) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 1 1) (s 2 1 1)) (clash02 (h.2.2 2 1) p4) (fun p8 =>
      step (h.1 4 3) (miss (a := x 4 3 0) (s 4 3 0)) (clash24 (h.2.2 3 1) p8) (fun p9 =>
      step (h.2.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 2 0) (s 2 2 0)) (clash10 (h.1 2 3) p8) (fun p10 =>
      step (h.2.2 4 2) (clash04 (h.2.1 0 2) p0) (miss (a := x 1 4 2) (s 1 4 2)) (clash02 (h.1 2 4) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash34 (h.2.1 4 2) p9))) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 2 4 1) (s 2 4 1))) (clash41 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p7 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (fun p8 =>
      step (h.1 4 1) (miss (a := x 4 1 0) (s 4 1 0)) (clash34 (h.2.2 1 1) p8) (clash14 (h.2.2 1 2) p6) (miss (a := x 4 1 3) (s 4 1 3)) (fun p9 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (fun p10 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (fun p11 =>
      step (h.2.1 3 2) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 1 2) p6) (clash23 (h.2.2 2 2) p11) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 4 2) (s 3 4 2))) (clash12 (h.2.1 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.2 1 4) p9))) (clash03 (h.2.2 2 1) p4) (miss (a := x 3 3 1) (s 3 3 1)) (clash13 (h.2.2 4 1) p7)) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (fun p6 =>
      step (h.2.1 3 3) (miss (a := x 3 0 3) (s 3 0 3)) (miss (a := x 3 1 3) (s 3 1 3)) (fun p7 =>
      step (h.1 4 2) (clash04 (h.2.2 2 0) p4) (miss (a := x 4 2 1) (s 4 2 1)) (miss (a := x 4 2 2) (s 4 2 2)) (clash34 (h.2.2 2 3) p7) (fun p8 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p9 =>
      step (h.1 1 1) (fun p10 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p10) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (fun p12 =>
      step (h.1 3 3) (fun p13 =>
      step (h.1 2 3) (clash32 (h.2.2 3 0) p13) (clash23 (h.2.1 2 1) p12) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 3 0) (clash30 (h.2.1 3 0) p13) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (miss (a := x 3 0 3) (s 3 0 3)) (fun p16 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p17 =>
      step (h.2.1 4 3) (clash24 (h.2.2 0 3) p17) (miss (a := x 4 1 3) (s 4 1 3)) (clash34 (h.2.2 2 3) p7) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 4 3) (s 4 4 3))) (clash32 (h.2.2 0 4) p16))) (miss (a := x 2 4 1) (s 2 4 1)) (clash34 (h.2.1 2 2) p14) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 3 4) p11)) (clash12 (h.2.2 2 2) p9) (clash32 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4)))) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p9) (clash41 (h.2.1 1 3) p6) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash41 (h.2.2 2 4) p8))) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 4 3) p6)) (clash01 (h.2.2 4 4) p2)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p6 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 1 1) p3) (fun p7 =>
      step (h.2.1 3 2) (clash03 (h.2.2 0 2) p0) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p9) (clash43 (h.2.1 1 1) p6) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p10 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.2 2 1) p7) (clash12 (h.2.2 2 2) p11) (fun p12 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (miss (a := x 4 1 3) (s 4 1 3)) (clash24 (h.2.2 2 3) p12) (clash04 (h.2.2 3 3) p1) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash32 (h.2.1 1 4) p10))) (miss (a := x 1 1 1) (s 1 1 1)) (clash31 (h.2.2 1 2) p8) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.1 3 2) p7) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 4 2) (s 3 4 2))) (miss (a := x 3 3 1) (s 3 3 1)) (clash13 (h.2.2 4 1) p6)) (miss (a := x 1 4 2) (s 1 4 2)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.1 1 2) (clash32 (h.2.1 1 0) p6) (miss (a := x 1 2 1) (s 1 2 1)) (fun p8 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 2 1) (clash02 (h.2.2 1 0) p3) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash12 (h.2.2 1 3) p9) (fun p10 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash12 (h.2.2 2 2) p8) (clash02 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (clash10 (h.2.1 2 4) p10))) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p7))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (miss (a := x 1 1 1) (s 1 1 1)) (fun p6 =>
      step (h.2.1 3 2) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 1 2) p6) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.2 2 1) p4) (clash32 (h.2.2 2 2) p7) (fun p8 =>
      step (h.2.2 1 3) (clash41 (h.2.1 0 3) p2) (clash01 (h.2.1 1 3) p5) (clash21 (h.2.1 2 3) p8) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 4 1 3) (s 4 1 3))) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 4 2) (s 3 4 2))) (clash01 (h.2.1 1 3) p5) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 0) (miss (a := x 1 0 0) (s 1 0 0)) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (clash04 (h.2.1 1 1) p5) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (fun p7 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (fun p8 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (miss (a := x 1 1 1) (s 1 1 1)) (clash21 (h.2.1 1 2) p8) (fun p9 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (fun p10 =>
      step (h.1 3 2) (miss (a := x 3 2 0) (s 3 2 0)) (fun p11 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash32 (h.2.2 2 1) p11) (clash12 (h.2.2 2 2) p8) (fun p12 =>
      step (h.1 2 0) (miss (a := x 2 0 0) (s 2 0 0)) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (clash20 (h.2.1 2 3) p12) (fun p13 =>
      step (h.1 2 1) (fun p14 =>
      step (h.1 2 4) (clash14 (h.2.1 2 0) p14) (miss (a := x 2 4 1) (s 2 4 1)) (fun p15 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p6) (fun p16 =>
      step (h.1 3 0) (fun p17 =>
      step (h.1 3 4) (clash04 (h.2.1 3 0) p17) (clash24 (h.2.1 3 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (miss (a := x 3 0 3) (s 3 0 3)) (clash23 (h.2.2 0 4) p13)) (clash43 (h.2.1 2 2) p15) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p7)) (miss (a := x 2 1 1) (s 2 1 1)) (miss (a := x 2 1 2) (s 2 1 2)) (clash12 (h.2.2 1 3) p9) (clash01 (h.2.1 2 4) p13))) (miss (a := x 2 2 4) (s 2 2 4))) (clash13 (h.2.2 2 2) p8) (clash32 (h.2.1 3 3) p10) (miss (a := x 3 2 4) (s 3 2 4))) (clash03 (h.2.2 3 4) p1)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 2 3) (s 1 2 3)) (clash42 (h.2.1 1 4) p7))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 0 2) p0) (fun p5 =>
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash31 (h.1 1 0) p5) (fun p6 =>
      step (h.2.2 1 3) (clash41 (h.2.1 0 3) p2) (clash01 (h.2.1 1 3) p5) (fun p7 =>
      step (h.1 2 2) (miss (a := x 2 2 0) (s 2 2 0)) (clash02 (h.2.1 2 1) p6) (fun p8 =>
      step (h.1 1 2) (clash01 (h.2.2 2 0) p4) (miss (a := x 1 2 1) (s 1 2 1)) (clash21 (h.2.2 2 2) p8) (miss (a := x 1 2 3) (s 1 2 3)) (fun p9 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (fun p10 =>
      step (h.1 1 3) (fun p11 =>
      step (h.1 2 3) (clash12 (h.2.2 3 0) p11) (clash03 (h.2.1 2 1) p6) (clash23 (h.2.1 2 2) p8) (miss (a := x 2 3 3) (s 2 3 3)) (miss (a := x 2 3 4) (s 2 3 4))) (clash43 (h.2.1 1 1) p10) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (miss (a := x 1 4 2) (s 1 4 2)) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p9))) (clash12 (h.2.1 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 4 1 3) (s 4 1 3))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (miss (a := x 1 0 4) (s 1 0 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

theorem case2616_partition : ∀ i j k, case2616_red i j k + case2616_blue i j k = 1 := by decide


def case2616_twice (i j k : Fin 5) : ℕ :=
  (([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem case2616_degree_two : Lines case2616_twice 2 ∧ (∀ i j k, case2616_twice i j k ≤ 2 * case2616_blue i j k) ∧ (∀ i j k, case2616_twice i j k = 2 ↔ i = 4 ∧ j = 1 ∧ k = 2) := by unfold Lines; decide

end AllObstructions
