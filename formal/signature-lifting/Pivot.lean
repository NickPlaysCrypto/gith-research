import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
namespace Pivot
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


def blue (i j k : Fin 5) : ℕ :=
  (([1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

def near (i j k : Fin 5) : ℕ :=
  (([1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0] : List ℕ)[25*i.val + 5*j.val + k.val]?).getD 0

theorem nearest : Lines near 1 ∧ near 0 2 2 = 1 ∧ blue 0 2 2 = 0 ∧ (∀ i j k, near i j k ≤ blue i j k ∨ (i = 0 ∧ j = 2 ∧ k = 2)) := by unfold Lines; decide

def enlarge121 (a b c : Fin 5) : ℕ := if a = 1 ∧ b = 2 ∧ c = 1 then 1 else blue a b c

theorem forbid121 : ¬ ContainsLatin enlarge121 := by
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
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (fun p6 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p7 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 1 0) p5) (clash30 (h.2.1 2 1) p7) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (clash02 (h.2.2 3 2) p3) (clash32 (h.2.2 3 3) p6) (miss (a := x 2 3 4) (s 2 3 4))) (clash03 (h.2.2 4 3) p4)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p6) (fun p7 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (fun p8 =>
      step (h.1 1 1) (fun p9 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p9) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p10 =>
      step (h.2.1 3 4) (clash23 (h.2.2 0 4) p6) (clash43 (h.2.2 1 4) p7) (miss (a := x 3 2 4) (s 3 2 4)) (clash13 (h.2.2 3 4) p10) (miss (a := x 3 4 4) (s 3 4 4)))) (clash01 (h.2.2 1 1) p1) (clash31 (h.2.2 1 2) p8) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 3 3) p3) (fun p7 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 1 1) p1) (fun p8 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash31 (h.2.2 2 1) p8) (fun p9 =>
      step (h.1 1 1) (fun p10 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p10) (fun p11 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p11) (fun p12 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash34 (h.2.2 2 1) p8) (miss (a := x 4 2 2) (s 4 2 2)) (fun p13 =>
      step (h.1 2 2) (fun p14 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p14) (fun p15 =>
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash34 (h.2.2 2 1) p8) (clash14 (h.2.2 3 1) p11) (clash24 (h.2.2 4 1) p15)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p9) (clash42 (h.2.2 2 3) p13) (miss (a := x 2 2 4) (s 2 2 4))) (clash04 (h.2.2 2 4) p2)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p6)) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.1 1 2) p9) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 3 3 1) (s 3 3 1)) (clash31 (h.1 3 4) p7)))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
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
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (clash42 (h.2.1 1 2) p6) (clash02 (h.2.1 1 3) p5) (fun p7 =>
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
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p2) (fun p7 =>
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
      step (h.2.1 1 0) (clash30 (h.1 1 0) p5) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 2 0) (s 1 2 0)) (fun p6 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p6) (fun p7 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash42 (h.2.2 3 1) p7) (clash02 (h.2.2 3 2) p3) (fun p8 =>
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (clash23 (h.2.2 3 3) p8) (clash03 (h.2.2 4 3) p4)) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.2 3 2) p3) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 1 4 0) (s 1 4 0))) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.2.1 4 4) (clash24 (h.2.2 0 4) p6) (fun p7 =>
      step (h.2.1 3 4) (clash23 (h.2.2 0 4) p6) (clash43 (h.2.2 1 4) p7) (miss (a := x 3 2 4) (s 3 2 4)) (fun p8 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p9 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.1 1 1) p9) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash32 (h.2.1 1 1) p9) (clash12 (h.2.1 1 2) p10) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash24 (h.2.1 1 3) p11) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p10) (fun p13 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p9) (fun p14 =>
      step (h.1 2 2) (fun p15 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p15) (fun p16 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p17 =>
      step (h.1 3 2) (clash23 (h.2.2 2 0) p15) (clash12 (h.2.1 3 1) p17) (fun p18 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 3 2) p18) (fun p19 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p19) (clash43 (h.1 4 1) p7) (clash14 (h.2.2 2 3) p11) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash23 (h.2.2 0 4) p6)) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash13 (h.2.2 1 2) p10) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p14) (clash12 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p8)) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.2.1 1 0) (clash30 (h.1 1 0) p5) (clash01 (h.2.2 1 0) p1) (miss (a := x 1 2 0) (s 1 2 0)) (fun p7 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p7) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p3) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (fun p9 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p10 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (clash31 (h.2.2 1 1) p10) (fun p11 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (fun p12 =>
      step (h.1 3 2) (fun p13 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p13) (clash14 (h.2.1 3 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (fun p14 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash34 (h.2.2 0 2) p9) (clash14 (h.2.2 0 3) p5) (fun p15 =>
      step (h.1 2 0) (fun p16 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p16) (fun p17 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p17) (fun p18 =>
      step (h.2.1 4 2) (clash34 (h.2.2 0 2) p9) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 3 2) p18) (clash04 (h.2.2 4 2) p4)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (clash42 (h.2.2 0 4) p15))) (miss (a := x 3 4 4) (s 3 4 4))) (clash12 (h.2.1 3 1) p10) (clash02 (h.2.1 3 2) p9) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash12 (h.2.1 1 2) p11) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash01 (h.2.1 3 2) p9) (miss (a := x 3 1 3) (s 3 1 3)) (clash31 (h.2.1 3 4) p8)) (clash13 (h.2.2 0 3) p5) (clash30 (h.2.1 3 4) p8))) (miss (a := x 1 4 0) (s 1 4 0)))) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
      step (h.2.1 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 0 1) p1) (fun p2 =>
      step (h.1 0 3) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 3 1) (s 0 3 1)) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash34 (h.2.1 0 2) p3) (clash14 (h.2.1 0 3) p1) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p6 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p7 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (fun p8 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (clash13 (h.2.1 1 1) p8) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p9 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.1 2 2) p7) (fun p10 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash12 (h.2.1 1 1) p8) (fun p11 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p11) (fun p12 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p13 =>
      step (h.1 2 4) (fun p14 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p8) (clash23 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (fun p15 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (fun p16 =>
      step (h.1 3 4) (clash23 (h.2.2 4 0) p14) (clash24 (h.2.1 3 1) p16) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p12) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 2 2) p11) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4)))) (clash34 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (clash23 (h.2.1 2 3) p10) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.2 4 4) p4)) (clash21 (h.2.2 2 3) p10) (clash32 (h.2.1 1 4) p9)) (miss (a := x 2 2 4) (s 2 2 4)))) (clash21 (h.2.2 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p6 =>
      step (h.2.1 4 2) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash43 (h.2.2 0 2) p7) (clash13 (h.2.2 0 3) p5) (fun p8 =>
      step (h.1 2 0) (fun p9 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p9) (fun p10 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p10) (clash02 (h.2.2 3 2) p3) (fun p11 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (miss (a := x 2 2 1) (s 2 2 1)) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash21 (h.2.1 2 2) p12) (clash02 (h.2.2 1 3) p1) (fun p13 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (fun p14 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash31 (h.2.2 2 1) p14) (clash42 (h.2.1 1 2) p6) (clash02 (h.2.1 1 3) p5) (fun p15 =>
      step (h.2.1 4 4) (clash24 (h.1 4 0) p7) (clash24 (h.2.2 1 4) p13) (clash14 (h.2.2 2 4) p15) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash23 (h.2.2 2 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4)))) (clash32 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (clash32 (h.2.2 0 4) p8))) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash14 (h.2.2 4 2) p6)) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (fun p5 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.1 1 0) p5) (clash31 (h.2.1 1 1) p6) (fun p7 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p5) (clash02 (h.2.2 0 1) p0) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash04 (h.2.2 1 3) p1) (fun p7 =>
      step (h.2.2 2 4) (clash04 (h.1 0 2) p2) (clash42 (h.2.1 1 4) p6) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 3 2 4) (s 3 2 4)) (clash34 (h.1 4 2) p7)) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3)))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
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
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (fun p12 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p7) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p12) (fun p13 =>
      step (h.1 3 2) (fun p14 =>
      step (h.1 3 3) (clash23 (h.2.1 3 0) p14) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 3 4) p11)) (clash03 (h.2.2 2 1) p4) (clash13 (h.2.2 2 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 3) p9) (clash32 (h.2.1 1 4) p11))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (clash40 (h.2.1 1 3) p9) (miss (a := x 1 0 4) (s 1 0 4))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash32 (h.2.2 4 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2))) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash12 (h.2.1 1 2) p5) (clash42 (h.2.1 1 3) p6) (fun p7 =>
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
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p7 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p5) (fun p8 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (fun p9 =>
      step (h.2.1 3 2) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 1 2) p5) (clash23 (h.2.2 2 2) p9) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 4 2) (s 3 4 2))) (clash12 (h.2.1 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash32 (h.2.2 1 4) p7))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash42 (h.2.1 0 4) p2)) (miss (a := x 0 1 2) (s 0 1 2)) (clash31 (h.2.1 0 3) p1) (miss (a := x 0 1 4) (s 0 1 4)))) (fun p1 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (clash04 (h.2.1 0 2) p0) (fun p2 =>
      step (h.1 0 1) (fun p3 =>
      step (h.1 0 2) (clash12 (h.2.1 0 0) p3) (fun p4 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p3) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 0) (clash30 (h.2.1 1 0) p6) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (fun p7 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 0 3) p7) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash14 (h.2.2 0 3) p7) (clash34 (h.2.2 0 4) p8))) (miss (a := x 1 0 4) (s 1 0 4))) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (clash01 (h.2.2 2 1) p4) (clash12 (h.2.1 1 2) p5) (fun p7 =>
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
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p7 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p5) (fun p8 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (fun p9 =>
      step (h.2.1 3 2) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 1 2) p5) (clash23 (h.2.2 2 2) p9) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 4 2) (s 3 4 2))) (clash12 (h.2.1 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash32 (h.2.2 1 4) p7)))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

def enlarge221 (a b c : Fin 5) : ℕ := if a = 2 ∧ b = 2 ∧ c = 1 then 1 else blue a b c

theorem forbid221 : ¬ ContainsLatin enlarge221 := by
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
      step (h.2.1 4 1) (miss (a := x 4 0 1) (s 4 0 1)) (miss (a := x 4 1 1) (s 4 1 1)) (clash04 (h.2.2 2 1) p2) (clash14 (h.2.2 3 1) p13) (clash24 (h.2.2 4 1) p17)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 2 1) p2) (clash12 (h.2.1 2 2) p15) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 1 3) p1) (clash42 (h.2.2 1 4) p14))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p7)) (clash31 (h.2.2 1 1) p11) (clash41 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash03 (h.2.2 2 1) p2) (miss (a := x 3 3 1) (s 3 3 1)) (clash31 (h.1 3 4) p10))) (miss (a := x 2 4 3) (s 2 4 3))) (clash14 (h.2.2 2 4) p7))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
      step (h.1 0 4) (miss (a := x 0 4 0) (s 0 4 0)) (miss (a := x 0 4 1) (s 0 4 1)) (fun p4 =>
      step (h.1 1 0) (clash01 (h.2.2 0 0) p0) (fun p5 =>
      step (h.1 1 3) (fun p6 =>
      step (h.1 1 1) (clash31 (h.2.1 1 0) p6) (clash01 (h.2.1 1 1) p5) (fun p7 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (clash12 (h.2.2 0 1) p5) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p7) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p8))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash03 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p3)) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p7 =>
      step (h.1 3 2) (fun p8 =>
      step (h.1 2 2) (clash32 (h.2.2 2 0) p8) (clash02 (h.2.2 2 1) p2) (clash12 (h.2.2 2 2) p7) (fun p9 =>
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
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p15 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (fun p16 =>
      step (h.1 2 2) (fun p17 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p17) (fun p18 =>
      step (h.1 3 2) (clash23 (h.2.2 2 0) p17) (clash12 (h.2.1 3 1) p15) (fun p19 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash20 (h.2.1 3 2) p19) (fun p20 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p20) (clash43 (h.1 4 1) p7) (clash14 (h.2.2 2 3) p11) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash23 (h.2.2 0 4) p6)) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6)) (clash42 (h.2.2 2 1) p16) (clash32 (h.2.1 2 2) p14) (clash12 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 4 2 2) (s 4 2 2)) (clash14 (h.2.2 2 3) p11) (clash04 (h.2.2 2 4) p2)) (clash13 (h.2.2 1 2) p10) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p8)) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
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
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p8) (clash23 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (fun p10 =>
      step (h.1 4 1) (fun p11 =>
      step (h.1 4 3) (clash13 (h.2.1 4 0) p11) (fun p12 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash42 (h.2.2 3 1) p12) (clash02 (h.2.2 3 2) p3) (fun p13 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (fun p14 =>
      step (h.1 2 4) (fun p15 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (clash23 (h.2.2 2 1) p14) (fun p16 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p16) (fun p17 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p18 =>
      step (h.1 4 4) (clash14 (h.2.1 4 0) p11) (clash34 (h.2.1 4 1) p12) (clash14 (h.2.2 4 2) p18) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash24 (h.2.1 1 3) p17) (clash01 (h.2.2 4 4) p4)) (clash32 (h.2.1 1 4) p9)) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash24 (h.2.1 2 1) p14) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash12 (h.2.1 2 2) p7) (clash32 (h.2.1 2 3) p13) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.2 3 2) p3) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash04 (h.2.2 1 3) p1) (clash34 (h.2.2 1 4) p10)))) (clash21 (h.2.2 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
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
      step (h.1 3 2) (clash03 (h.2.2 2 0) p2) (fun p8 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p2) (clash32 (h.2.2 2 1) p8) (clash12 (h.2.2 2 2) p7) (fun p9 =>
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash04 (h.2.2 1 3) p1) (clash24 (h.2.2 2 3) p9) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (miss (a := x 2 2 4) (s 2 2 4))) (clash13 (h.2.2 2 2) p7) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash02 (h.2.1 1 3) p5) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 0) (s 0 3 0)) (miss (a := x 0 4 0) (s 0 4 0))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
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
      step (h.1 2 2) (clash42 (h.2.1 2 0) p7) (clash02 (h.2.2 2 1) p4) (clash12 (h.2.2 2 2) p12) (fun p13 =>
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
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (clash42 (h.2.1 2 1) p7) (clash32 (h.2.1 2 2) p8) (fun p9 =>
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
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p3) (clash13 (h.2.2 1 2) p5) (miss (a := x 3 1 3) (s 3 1 3)) (fun p8 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash12 (h.2.2 1 2) p5) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p10 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p10) (clash24 (h.2.2 1 3) p9) (clash14 (h.2.2 2 3) p7) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash10 (h.2.1 3 4) p8)) (clash32 (h.2.2 1 4) p8))) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

def enlarge301 (a b c : Fin 5) : ℕ := if a = 3 ∧ b = 0 ∧ c = 1 then 1 else blue a b c

theorem forbid301 : ¬ ContainsLatin enlarge301 := by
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
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash03 (h.2.2 1 1) p1) (fun p13 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p14 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (clash32 (h.2.2 0 1) p14) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p15 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p10) (fun p16 =>
      step (h.1 2 2) (fun p17 =>
      step (h.1 3 2) (clash23 (h.2.2 2 0) p17) (clash02 (h.2.1 3 1) p14) (clash13 (h.2.2 2 2) p6) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p6) (clash12 (h.2.1 2 3) p16) (miss (a := x 2 2 4) (s 2 2 4))) (clash01 (h.2.1 2 4) p15))) (clash10 (h.2.1 3 2) p13) (clash13 (h.2.2 0 3) p5) (clash30 (h.2.1 3 4) p12)) (miss (a := x 3 1 3) (s 3 1 3)) (clash31 (h.2.1 3 4) p12))) (clash14 (h.2.2 3 1) p9) (clash24 (h.2.2 3 2) p10) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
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
      step (h.2.1 4 2) (fun p11 =>
      step (h.2.1 4 4) (clash24 (h.1 4 0) p11) (fun p12 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (fun p13 =>
      step (h.1 2 2) (fun p14 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p14) (fun p15 =>
      step (h.1 2 0) (clash02 (h.2.2 0 0) p0) (clash40 (h.2.1 2 1) p15) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p16 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p17 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash01 (h.2.1 3 1) p17) (clash23 (h.2.2 1 2) p13) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p12)) (clash43 (h.2.2 0 2) p11) (clash13 (h.2.2 0 3) p5) (clash23 (h.2.2 0 4) p16))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.1 2 2) p13) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 1 3) p1) (clash42 (h.2.2 1 4) p12)) (clash14 (h.2.2 2 4) p7) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4))) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash14 (h.2.2 4 2) p6))) (miss (a := x 2 4 3) (s 2 4 3))) (clash14 (h.2.2 2 4) p7))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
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
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (clash20 (h.2.1 3 2) p18) (fun p19 =>
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p19) (clash43 (h.1 4 1) p7) (clash14 (h.2.2 2 3) p11) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash23 (h.2.2 0 4) p6)) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash13 (h.2.2 1 2) p10) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p14) (clash12 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p8)) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p6 =>
      step (h.1 1 1) (clash01 (h.2.2 1 0) p1) (fun p7 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash01 (h.2.2 4 2) p4) (clash04 (h.2.1 1 3) p5) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p9) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p3) (fun p10 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (fun p11 =>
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
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (clash03 (h.2.2 0 1) p0) (clash43 (h.2.2 0 2) p8) (clash13 (h.2.2 0 3) p5) (fun p9 =>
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
      step (h.1 1 0) (fun p6 =>
      step (h.1 1 3) (clash03 (h.2.1 1 0) p6) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p7 =>
      step (h.1 3 3) (fun p8 =>
      step (h.1 3 2) (clash32 (h.2.1 3 0) p8) (clash03 (h.2.2 2 1) p4) (fun p9 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p9) (fun p10 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p11 =>
      step (h.1 2 2) (fun p12 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p12) (fun p13 =>
      step (h.1 2 0) (clash12 (h.2.2 0 0) p6) (clash40 (h.2.1 2 1) p13) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (fun p14 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p13) (fun p15 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 3 2) p15) (clash14 (h.2.2 4 2) p11)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4)))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.2 2 2) p9) (clash12 (h.2.2 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (clash24 (h.2.1 1 3) p10) (clash01 (h.2.2 4 4) p2)) (clash32 (h.2.1 1 4) p7)) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 3 4) p7))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (fun p6 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p7 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash42 (h.2.1 1 2) p7) (clash02 (h.2.1 1 3) p6) (fun p8 =>
      step (h.1 1 3) (fun p9 =>
      step (h.1 3 3) (clash13 (h.2.2 3 0) p9) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (fun p10 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p11 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p5) (fun p12 =>
      step (h.1 3 2) (fun p13 =>
      step (h.1 3 4) (clash24 (h.2.1 3 0) p13) (clash04 (h.2.1 3 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (fun p14 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash14 (h.2.2 0 3) p6) (fun p15 =>
      step (h.1 2 0) (fun p16 =>
      step (h.1 2 4) (clash04 (h.2.1 2 0) p16) (fun p17 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p17) (fun p18 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 3 2) p18) (clash14 (h.2.2 4 2) p7)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash32 (h.2.2 0 1) p11) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (clash42 (h.2.2 0 4) p15))) (miss (a := x 3 4 4) (s 3 4 4))) (clash03 (h.2.2 2 1) p4) (clash12 (h.2.1 3 2) p12) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash31 (h.2.1 3 4) p10)) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 0 3) p6) (clash30 (h.2.1 3 4) p10))) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash23 (h.2.1 1 4) p8))) (clash04 (h.2.1 1 3) p6) (clash01 (h.2.2 4 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (fun p5 =>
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
      step (h.1 3 3) (clash13 (h.2.2 3 0) p6) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash14 (h.2.2 0 3) p7) (fun p9 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p10 =>
      step (h.1 2 0) (fun p11 =>
      step (h.1 3 4) (fun p12 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 2 0) (s 4 2 0)) (clash14 (h.2.2 3 0) p6) (clash34 (h.2.2 4 0) p12)) (clash04 (h.2.1 3 1) p10) (miss (a := x 3 4 2) (s 3 4 2)) (clash03 (h.2.2 4 3) p2) (miss (a := x 3 4 4) (s 3 4 4))) (clash32 (h.2.2 0 1) p10) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (clash42 (h.2.2 0 4) p9)) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 0 3) p7) (clash43 (h.2.2 0 4) p9))) (clash03 (h.2.2 3 4) p1)) (miss (a := x 1 0 4) (s 1 0 4))) (clash13 (h.2.1 1 1) p5) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (fun p7 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash14 (h.2.2 2 3) p7) (fun p8 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (fun p9 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (clash01 (h.2.1 4 3) p9) (clash21 (h.2.1 4 4) p8)) (clash20 (h.2.1 4 4) p8))) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (fun p3 =>
      step (h.1 0 2) (fun p4 =>
      step (h.1 1 1) (fun p5 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p5) (fun p6 =>
      step (h.1 1 0) (clash10 (h.2.1 1 0) p5) (clash30 (h.2.1 1 1) p6) (miss (a := x 1 0 2) (s 1 0 2)) (fun p7 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash14 (h.2.2 0 3) p7) (fun p8 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (fun p9 =>
      step (h.1 2 0) (fun p10 =>
      step (h.1 3 2) (clash03 (h.2.2 2 0) p4) (clash02 (h.2.1 3 1) p9) (fun p11 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash31 (h.2.2 2 2) p11) (clash02 (h.2.1 1 3) p7) (fun p12 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (fun p13 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.2 2 2) p11) (fun p14 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash12 (h.2.2 3 1) p6) (fun p15 =>
      step (h.2.1 4 2) (clash04 (h.2.2 0 2) p0) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 3 2) p15) (clash14 (h.2.2 4 2) p13)) (clash23 (h.2.1 2 3) p14) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 2 4) (s 2 2 4))) (clash01 (h.2.2 4 3) p2) (clash24 (h.2.1 1 4) p12))) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (clash32 (h.2.2 0 1) p9) (miss (a := x 2 0 2) (s 2 0 2)) (miss (a := x 2 0 3) (s 2 0 3)) (clash42 (h.2.2 0 4) p8)) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 0 3) p7) (clash43 (h.2.2 0 4) p8))) (miss (a := x 1 0 4) (s 1 0 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash01 (h.2.2 3 4) p1)) (clash01 (h.2.2 1 1) p3) (fun p5 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash14 (h.2.1 1 2) p5) (clash01 (h.2.2 4 3) p2) (fun p6 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (clash12 (h.2.1 1 2) p5) (fun p7 =>
      step (h.1 2 2) (clash02 (h.2.2 2 0) p4) (miss (a := x 2 2 1) (s 2 2 1)) (fun p8 =>
      step (h.2.1 3 2) (clash03 (h.2.2 0 2) p0) (clash13 (h.2.2 1 2) p5) (clash23 (h.2.2 2 2) p8) (miss (a := x 3 3 2) (s 3 3 2)) (miss (a := x 3 4 2) (s 3 4 2))) (clash12 (h.2.2 2 3) p7) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash12 (h.2.1 0 1) p3) (miss (a := x 0 2 2) (s 0 2 2)) (miss (a := x 0 2 3) (s 0 2 3)) (clash32 (h.2.1 0 4) p1)) (miss (a := x 0 1 2) (s 0 1 2)) (clash41 (h.2.1 0 3) p2) (miss (a := x 0 1 4) (s 0 1 4))) (clash34 (h.2.1 0 4) p1))) (miss (a := x 0 0 3) (s 0 0 3)) (miss (a := x 0 0 4) (s 0 0 4))

def enlarge323 (a b c : Fin 5) : ℕ := if a = 3 ∧ b = 2 ∧ c = 3 then 1 else blue a b c

theorem forbid323 : ¬ ContainsLatin enlarge323 := by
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
      step (h.1 2 2) (fun p11 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p11) (fun p12 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 1 0) p5) (clash40 (h.2.1 2 1) p12) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p8)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p6) (clash32 (h.2.1 2 3) p10) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash01 (h.2.2 1 1) p1) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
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
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 2 3) p8) (clash23 (h.2.2 3 3) p9) (fun p10 =>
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
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash04 (h.2.2 1 3) p1) (fun p8 =>
      step (h.2.2 2 4) (clash14 (h.1 0 2) p2) (clash42 (h.2.1 1 4) p6) (miss (a := x 2 2 4) (s 2 2 4)) (miss (a := x 3 2 4) (s 3 2 4)) (clash34 (h.1 4 2) p8)) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash02 (h.2.1 1 3) p5) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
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
      step (h.1 2 2) (fun p12 =>
      step (h.2.2 0 0) (clash10 (h.1 0 0) p0) (clash30 (h.1 1 0) p5) (clash20 (h.2.1 2 0) p12) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p6) (clash32 (h.2.1 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 2 3 4) (s 2 3 4))) (clash04 (h.2.2 3 2) p3) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash24 (h.2.1 0 4) p2)) (fun p3 =>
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
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p19) (clash43 (h.1 4 1) p7) (clash14 (h.2.2 2 3) p11) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash23 (h.2.2 0 4) p6)) (clash13 (h.2.2 2 3) p11) (miss (a := x 3 2 4) (s 3 2 4))) (clash13 (h.2.2 1 2) p10) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p14) (clash12 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p8)) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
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
      step (h.1 3 4) (clash23 (h.2.2 4 0) p14) (clash24 (h.2.1 3 1) p16) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p12) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 2 2) p11) (clash23 (h.2.2 2 3) p10) (miss (a := x 3 2 4) (s 3 2 4)))) (clash34 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (clash23 (h.2.1 2 3) p10) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.2 4 4) p4)) (clash21 (h.2.2 2 3) p10) (clash32 (h.2.1 1 4) p9)) (miss (a := x 2 2 4) (s 2 2 4)))) (clash21 (h.2.2 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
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
      step (h.1 3 3) (clash23 (h.2.1 3 0) p14) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 3 4) p11)) (clash03 (h.2.2 2 1) p4) (clash13 (h.2.2 2 2) p12) (clash23 (h.2.2 2 3) p13) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 3) p9) (clash32 (h.2.1 1 4) p11))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (clash40 (h.2.1 1 3) p9) (miss (a := x 1 0 4) (s 1 0 4))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash32 (h.2.2 4 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2))) (fun p5 =>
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
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash34 (h.2.2 2 1) p12) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p9) (clash02 (h.2.1 4 4) p14))) (clash24 (h.2.2 1 4) p10)) (clash12 (h.2.1 3 2) p11) (clash23 (h.2.2 2 3) p9) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p10))) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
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

def enlarge324 (a b c : Fin 5) : ℕ := if a = 3 ∧ b = 2 ∧ c = 4 then 1 else blue a b c

theorem forbid324 : ¬ ContainsLatin enlarge324 := by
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
      step (h.2.1 3 4) (clash23 (h.2.2 0 4) p6) (clash43 (h.2.2 1 4) p7) (clash03 (h.2.2 2 4) p2) (clash13 (h.2.2 3 4) p10) (miss (a := x 3 4 4) (s 3 4 4)))) (clash01 (h.2.2 1 1) p1) (clash31 (h.2.2 1 2) p8) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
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
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (fun p11 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p2) (miss (a := x 4 2 2) (s 4 2 2)) (fun p12 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p13 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p13) (fun p14 =>
      step (h.1 2 2) (fun p15 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p15) (fun p16 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash43 (h.2.1 2 1) p16) (clash02 (h.2.2 3 2) p3) (fun p17 =>
      step (h.1 3 2) (clash23 (h.2.2 2 0) p15) (clash03 (h.2.2 2 1) p2) (clash13 (h.2.2 2 2) p13) (miss (a := x 3 2 3) (s 3 2 3)) (fun p18 =>
      step (h.1 3 3) (fun p19 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p19) (clash14 (h.2.1 3 1) p11) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p14) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash23 (h.2.2 3 3) p17) (clash13 (h.2.2 3 4) p9))) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.1 2 2) p7) (clash42 (h.2.2 2 3) p12) (miss (a := x 2 2 4) (s 2 2 4))) (clash01 (h.2.2 4 4) p4)) (clash41 (h.2.2 2 3) p12) (clash32 (h.2.1 1 4) p9)) (clash12 (h.2.1 4 4) p10)) (clash23 (h.2.2 1 2) p7) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p10)))) (clash01 (h.2.1 1 1) p5) (clash21 (h.2.2 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p6))) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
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
      step (h.2.1 4 3) (clash14 (h.2.2 0 3) p5) (clash04 (h.2.2 1 3) p1) (fun p8 =>
      step (h.1 2 2) (fun p9 =>
      step (h.1 2 4) (clash24 (h.2.1 2 0) p9) (fun p10 =>
      step (h.2.2 0 1) (clash01 (h.1 0 0) p0) (clash31 (h.1 1 0) p5) (clash40 (h.2.1 2 1) p10) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash12 (h.2.2 4 4) p6)) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p7) (clash42 (h.2.2 2 3) p8) (miss (a := x 2 2 4) (s 2 2 4))) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash02 (h.2.1 1 3) p5) (clash42 (h.2.1 1 4) p6))) (miss (a := x 1 0 4) (s 1 0 4))) (clash14 (h.2.1 0 3) p1) (clash34 (h.2.1 0 4) p3))) (miss (a := x 0 3 1) (s 0 3 1)) (miss (a := x 0 4 1) (s 0 4 1))) (miss (a := x 0 1 4) (s 0 1 4))) (fun p0 =>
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
      step (h.2.1 3 4) (clash23 (h.2.2 0 4) p6) (clash43 (h.2.2 1 4) p7) (clash03 (h.2.2 2 4) p2) (fun p8 =>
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
      step (h.2.1 4 3) (clash34 (h.2.2 0 3) p19) (clash43 (h.1 4 1) p7) (clash14 (h.2.2 2 3) p11) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 4 3) (s 4 4 3))) (clash23 (h.2.2 0 4) p6)) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 2 4) p2)) (clash13 (h.2.2 1 2) p10) (miss (a := x 3 1 3) (s 3 1 3)) (clash43 (h.2.2 1 4) p7)) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash04 (h.2.1 2 4) p6)) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p14) (clash12 (h.2.2 2 3) p11) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash31 (h.2.2 3 4) p8)) (miss (a := x 3 4 4) (s 3 4 4))) (clash04 (h.2.2 2 4) p2) (miss (a := x 4 3 4) (s 4 3 4)) (miss (a := x 4 4 4) (s 4 4 4)))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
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
      step (h.1 3 4) (clash23 (h.2.2 4 0) p14) (clash24 (h.2.1 3 1) p16) (miss (a := x 3 4 2) (s 3 4 2)) (clash13 (h.2.2 4 3) p12) (miss (a := x 3 4 4) (s 3 4 4))) (clash13 (h.2.2 2 2) p11) (miss (a := x 3 2 3) (s 3 2 3)) (clash12 (h.2.1 3 4) p15))) (clash34 (h.2.1 2 1) p13) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p4)) (clash02 (h.2.2 3 2) p3) (clash23 (h.2.1 2 3) p10) (miss (a := x 2 3 4) (s 2 3 4))) (clash01 (h.2.2 4 4) p4)) (clash21 (h.2.2 2 3) p10) (clash32 (h.2.1 1 4) p9)) (miss (a := x 2 2 4) (s 2 2 4)))) (clash21 (h.2.2 1 2) p7) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.2 1 3) p1) (clash01 (h.2.1 2 4) p6))) (clash01 (h.2.2 0 1) p0) (miss (a := x 1 0 2) (s 1 0 2)) (fun p5 =>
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
      step (h.1 3 3) (fun p14 =>
      step (h.2.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 2 0) (s 4 2 0)) (clash34 (h.2.2 3 0) p14) (clash24 (h.2.2 4 0) p7)) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 3 4) p11)) (miss (a := x 2 2 4) (s 2 2 4))) (clash42 (h.2.1 1 3) p9) (clash32 (h.2.1 1 4) p11))) (clash10 (h.2.1 1 1) p5) (miss (a := x 1 0 2) (s 1 0 2)) (clash40 (h.2.1 1 3) p9) (miss (a := x 1 0 4) (s 1 0 4))) (clash01 (h.2.2 4 4) p2)) (miss (a := x 4 4 3) (s 4 4 3)) (miss (a := x 4 4 4) (s 4 4 4))) (clash32 (h.2.2 4 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2))) (fun p5 =>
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
      step (h.1 4 1) (clash14 (h.2.2 1 0) p5) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (fun p12 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash10 (h.2.1 4 3) p12) (fun p13 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash03 (h.2.2 0 2) p0) (fun p14 =>
      step (h.1 1 0) (clash10 (h.2.1 1 0) p5) (fun p15 =>
      step (h.1 1 3) (clash13 (h.2.1 1 0) p5) (clash03 (h.2.1 1 1) p15) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (fun p16 =>
      step (h.1 1 2) (miss (a := x 1 2 0) (s 1 2 0)) (miss (a := x 1 2 1) (s 1 2 1)) (fun p17 =>
      step (h.1 1 4) (miss (a := x 1 4 0) (s 1 4 0)) (miss (a := x 1 4 1) (s 1 4 1)) (clash24 (h.2.1 1 2) p17) (fun p18 =>
      step (h.1 3 3) (fun p19 =>
      step (h.1 3 4) (clash34 (h.2.1 3 0) p19) (clash23 (h.2.2 4 1) p7) (miss (a := x 3 4 2) (s 3 4 2)) (clash04 (h.2.1 3 3) p14) (miss (a := x 3 4 4) (s 3 4 4))) (miss (a := x 3 3 1) (s 3 3 1)) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p1) (clash13 (h.2.2 3 4) p16)) (clash01 (h.2.2 4 4) p2)) (clash21 (h.2.2 2 3) p9) (clash32 (h.2.1 1 4) p16))) (miss (a := x 1 0 2) (s 1 0 2)) (clash31 (h.2.2 0 3) p14) (miss (a := x 1 0 4) (s 1 0 4))) (clash43 (h.2.2 0 4) p13))) (clash24 (h.2.2 1 4) p10)) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p10))) (miss (a := x 2 2 4) (s 2 2 4))) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 4 0 0) (s 4 0 0))) (clash01 (h.2.2 1 1) p3) (fun p5 =>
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

def enlarge331 (a b c : Fin 5) : ℕ := if a = 3 ∧ b = 3 ∧ c = 1 then 1 else blue a b c

theorem forbid331 : ¬ ContainsLatin enlarge331 := by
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
      step (h.1 3 3) (clash43 (h.2.2 3 0) p11) (clash13 (h.2.2 3 1) p9) (miss (a := x 3 3 2) (s 3 3 2)) (clash03 (h.2.2 3 3) p3) (fun p12 =>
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
      step (h.2.1 4 2) (fun p11 =>
      step (h.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 0 1) (s 3 0 1)) (clash43 (h.2.2 0 2) p11) (clash13 (h.2.2 0 3) p5) (fun p12 =>
      step (h.2.2 3 4) (clash24 (h.1 0 3) p3) (clash23 (h.2.1 1 4) p7) (miss (a := x 2 3 4) (s 2 3 4)) (clash03 (h.2.1 3 4) p12) (miss (a := x 4 3 4) (s 4 3 4)))) (miss (a := x 4 1 2) (s 4 1 2)) (miss (a := x 4 2 2) (s 4 2 2)) (clash04 (h.2.2 3 2) p3) (clash14 (h.2.2 4 2) p6))) (miss (a := x 2 4 3) (s 2 4 3))) (clash14 (h.2.2 2 4) p7))) (clash04 (h.2.1 1 3) p5) (clash01 (h.2.2 4 4) p4)) (miss (a := x 1 0 4) (s 1 0 4)))) (clash13 (h.2.1 0 3) p1) (fun p3 =>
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
      step (h.2.1 3 3) (clash13 (h.2.2 0 3) p5) (miss (a := x 3 1 3) (s 3 1 3)) (miss (a := x 3 2 3) (s 3 2 3)) (clash03 (h.2.2 3 3) p3) (fun p10 =>
      step (h.2.1 3 0) (miss (a := x 3 0 0) (s 3 0 0)) (miss (a := x 3 1 0) (s 3 1 0)) (fun p11 =>
      step (h.1 2 2) (clash32 (h.2.2 2 0) p11) (miss (a := x 2 2 1) (s 2 2 1)) (clash12 (h.2.2 2 2) p6) (fun p12 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (fun p13 =>
      step (h.1 4 3) (clash14 (h.2.2 3 0) p9) (clash23 (h.2.1 4 1) p13) (fun p14 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (fun p15 =>
      step (h.2.1 3 1) (miss (a := x 3 0 1) (s 3 0 1)) (clash13 (h.2.2 1 1) p7) (clash01 (h.1 3 2) p11) (clash23 (h.2.2 3 1) p15) (clash31 (h.1 3 4) p10)) (clash42 (h.2.2 3 2) p14) (clash02 (h.2.2 3 3) p3) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 4 3 3) (s 4 3 3)) (miss (a := x 4 3 4) (s 4 3 4))) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p12) (clash04 (h.2.2 2 4) p2)) (miss (a := x 2 2 4) (s 2 2 4))) (clash13 (h.2.2 3 0) p9) (clash30 (h.1 3 4) p10))) (clash13 (h.2.1 1 1) p7) (miss (a := x 1 3 2) (s 1 3 2)) (miss (a := x 1 3 3) (s 1 3 3)) (clash43 (h.2.1 1 4) p8))) (clash21 (h.2.1 1 2) p6) (miss (a := x 1 1 3) (s 1 1 3)) (miss (a := x 1 1 4) (s 1 1 4))) (clash02 (h.2.1 1 3) p5) (clash01 (h.2.2 2 4) p2)) (miss (a := x 1 0 4) (s 1 0 4))) (clash34 (h.2.1 0 3) p3) (clash24 (h.2.1 0 4) p2)) (clash23 (h.2.1 0 4) p2))) (clash01 (h.2.1 0 1) p0) (miss (a := x 0 1 2) (s 0 1 2)) (fun p1 =>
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
      step (h.2.2 0 1) (clash21 (h.1 0 0) p0) (clash10 (h.2.1 1 1) p5) (fun p6 =>
      step (h.1 2 3) (miss (a := x 2 3 0) (s 2 3 0)) (clash03 (h.2.1 2 1) p6) (fun p7 =>
      step (h.1 2 4) (fun p8 =>
      step (h.1 2 2) (clash42 (h.2.1 2 0) p8) (miss (a := x 2 2 1) (s 2 2 1)) (clash32 (h.2.1 2 2) p7) (fun p9 =>
      step (h.1 2 1) (miss (a := x 2 1 0) (s 2 1 0)) (miss (a := x 2 1 1) (s 2 1 1)) (clash31 (h.2.1 2 2) p7) (clash21 (h.2.1 2 3) p9) (fun p10 =>
      step (h.1 3 1) (miss (a := x 3 1 0) (s 3 1 0)) (clash13 (h.2.2 1 1) p5) (fun p11 =>
      step (h.1 3 2) (fun p12 =>
      step (h.1 4 1) (clash04 (h.2.2 1 0) p3) (miss (a := x 4 1 1) (s 4 1 1)) (miss (a := x 4 1 2) (s 4 1 2)) (fun p13 =>
      step (h.1 4 0) (miss (a := x 4 0 0) (s 4 0 0)) (miss (a := x 4 0 1) (s 4 0 1)) (clash04 (h.2.2 0 2) p0) (clash10 (h.2.1 4 3) p13) (fun p14 =>
      step (h.1 4 2) (miss (a := x 4 2 0) (s 4 2 0)) (clash04 (h.2.2 2 1) p4) (miss (a := x 4 2 2) (s 4 2 2)) (clash24 (h.2.2 2 3) p9) (clash02 (h.2.1 4 4) p14))) (clash24 (h.2.2 1 4) p10)) (clash03 (h.2.2 2 1) p4) (clash12 (h.2.1 3 2) p11) (miss (a := x 3 2 3) (s 3 2 3)) (miss (a := x 3 2 4) (s 3 2 4))) (miss (a := x 3 1 3) (s 3 1 3)) (clash23 (h.2.2 1 4) p10))) (miss (a := x 2 2 4) (s 2 2 4))) (clash04 (h.2.1 2 1) p6) (miss (a := x 2 4 2) (s 2 4 2)) (miss (a := x 2 4 3) (s 2 4 3)) (clash02 (h.2.2 4 4) p2)) (clash02 (h.2.2 3 3) p1) (miss (a := x 2 3 4) (s 2 3 4))) (miss (a := x 3 0 1) (s 3 0 1)) (miss (a := x 4 0 1) (s 4 0 1))) (fun p5 =>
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

end Pivot
