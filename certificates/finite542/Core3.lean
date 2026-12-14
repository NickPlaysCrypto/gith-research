import Core2

open Finset
namespace OMA.Finite542Modular
def checkStreamState (C : PCert) : ℕ → ℕ → Bool × ℕ × ℕ × ℕ × Bool × ℕ →
    Bool × ℕ × ℕ × ℕ × Bool × ℕ
  | 0, _, st => st
  | n + 1, s, st =>
    if !st.1 then (false, 0, 0, 0, false, 0)
    else
      let word := s &&& 1048575
      let j := word &&& 2047
      let bi := (word >>> 11) &&& 255
      let chk := (word >>> 19) == 1
      let st' := stepCheckOne C st (bi, j, chk)
      if !st'.1 then (false, 0, 0, 0, false, 0)
      else checkStreamState C n (s >>> 20) st'

def checkChunks (C : PCert) (cs : List (ℕ × ℕ)) : Bool :=
  let st := cs.foldl (fun st p => checkStreamState C p.1 p.2 st) (true, 0, 0, 0, false, 0)
  st.1 && st.2.2.2.2.1 && (st.2.2.2.2.2 == expectedCount C)

def runStepBody (C : PCert) (gt pos neg bi j : ℕ) (chk : Bool) : Bool × ℕ × ℕ :=
  let di := (gt >>> ((j % pOf C.nD) <<< 2)) &&& 15
  let w := wExt C bi di
  let wp := wExtPrev C bi di
  let (pos', neg') :=
    if w == wp then (pos, neg)
    else
      let inv := SINV / j
      (pos + w * inv, neg + wp * inv)
  if chk && pos' < neg' + threshAt C (loExt C bi * j) then (false, pos', neg')
  else (true, pos', neg')

def runStream (C : PCert) (gt : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, _, pos, neg => (true, pos, neg)
  | n + 1, s, pos, neg =>
    let word := s &&& 1048575
    let j := word &&& 2047
    let bi := (word >>> 11) &&& 255
    let chk := (word >>> 19) == 1
    let st' := runStepBody C gt pos neg bi j chk
    if st'.1 then runStream C gt n (s >>> 20) st'.2.1 st'.2.2 else st'

def runChunksBool (C : PCert) (gt : ℕ) (cs : List (ℕ × ℕ)) : Bool :=
  (cs.foldl (fun st p => if st.1 then runStream C gt p.1 p.2 st.2.1 st.2.2 else st) (true, 0, 0)).1

def stepCheckList (C : PCert) (l : List (ℕ × ℕ × Bool))
    (st : Bool × ℕ × ℕ × ℕ × Bool × ℕ) : Bool × ℕ × ℕ × ℕ × Bool × ℕ :=
  l.foldl (stepCheckOne C) st

lemma stepCheckList_false (C : PCert) (l : List (ℕ × ℕ × Bool)) (a b c : ℕ) (d : Bool) (e : ℕ) :
    stepCheckList C l (false, a, b, c, d, e) =
      if l.isEmpty then (false, a, b, c, d, e) else (false, 0, 0, 0, false, 0) := by
  cases l with
  | nil => rfl
  | cons x tl =>
    simp only [stepCheckList, List.foldl_cons, stepCheckOne, Bool.not_false, ↓reduceIte,
      List.isEmpty_cons, Bool.false_eq_true]
    induction tl with
    | nil => rfl
    | cons _ t' ih => simp only [List.foldl_cons, stepCheckOne, Bool.not_false, ↓reduceIte]; exact ih

lemma stepCheckList_false0 (C : PCert) (l : List (ℕ × ℕ × Bool)) :
    stepCheckList C l (false, 0, 0, 0, false, 0) = (false, 0, 0, 0, false, 0) := by
  have := stepCheckList_false C l 0 0 0 false 0
  rw [this]; split_ifs <;> rfl

lemma stepCheckOne_shape (C : PCert) (st : Bool × ℕ × ℕ × ℕ × Bool × ℕ) (e : ℕ × ℕ × Bool) :
    (stepCheckOne C st e).1 = true ∨ stepCheckOne C st e = (false, 0, 0, 0, false, 0) := by
  rcases st with ⟨ok, prevM, prevBi, prevJ, prevChk, cnt⟩
  unfold stepCheckOne
  cases ok
  · exact Or.inr rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (!(decide (e.1 < nBExt C) && decide (1 ≤ e.2.1) && decide (loExt C e.1 * e.2.1 ≤ C.uSwHi)) ||
        !(if prevM == 0 then true
          else if prevM < loExt C e.1 * e.2.1 then prevChk
          else if prevM == loExt C e.1 * e.2.1 then (!prevChk) && ((prevBi < e.1) || (prevBi == e.1 && prevJ < e.2.1))
          else false)) = true
    · rw [if_pos h]; exact Or.inr rfl
    · rw [if_neg h]; exact Or.inl rfl

lemma checkStreamState_eq (C : PCert) (n s : ℕ) (st : Bool × ℕ × ℕ × ℕ × Bool × ℕ) :
    (st.1 = true ∨ st = (false, 0, 0, 0, false, 0)) →
    checkStreamState C n s st = stepCheckList C (decodeChunk n s) st := by
  induction n generalizing s st with
  | zero => intro _; rfl
  | succ k ih =>
    intro hst
    simp only [checkStreamState, decodeChunk, stepCheckList, List.foldl_cons]
    rcases st with ⟨ok, prevM, prevBi, prevJ, prevChk, cnt⟩
    cases ok
    · have h0 : (false, prevM, prevBi, prevJ, prevChk, cnt) = (false, 0, 0, 0, false, 0) := by
        rcases hst with h | h
        · simp at h
        · exact h
      rw [h0]; simp only [Bool.not_false, ↓reduceIte, stepCheckOne]
      exact (stepCheckList_false0 C _).symm
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set e := ((s &&& 1048575) >>> 11 &&& 255, s &&& 1048575 &&& 2047, (s &&& 1048575) >>> 19 == 1)
      rcases stepCheckOne_shape C (true, prevM, prevBi, prevJ, prevChk, cnt) e with hok' | hf'
      · rw [hok']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih (s >>> 20) _ (Or.inl hok')
      · rw [hf']; simp only [Bool.not_false, ↓reduceIte]
        exact (stepCheckList_false0 C _).symm

lemma foldl_stepCheckList_flatten (C : PCert) (cs : List (ℕ × ℕ))
    (st : Bool × ℕ × ℕ × ℕ × Bool × ℕ) (hst : st.1 = true ∨ st = (false, 0, 0, 0, false, 0)) :
    cs.foldl (fun st p => checkStreamState C p.1 p.2 st) st =
      stepCheckList C (decodeChunks cs) st := by
  induction cs generalizing st with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.foldl_cons, decodeChunks, List.map_cons, List.flatten_cons, stepCheckList, List.foldl_append]
    rw [checkStreamState_eq C p.1 p.2 st hst]
    have hnext : (stepCheckList C (decodeChunk p.1 p.2) st).1 = true ∨
        stepCheckList C (decodeChunk p.1 p.2) st = (false, 0, 0, 0, false, 0) := by
      have hpres : ∀ l : List (ℕ × ℕ × Bool), ∀ s0,
          (s0.1 = true ∨ s0 = (false, 0, 0, 0, false, 0)) →
          (stepCheckList C l s0).1 = true ∨ stepCheckList C l s0 = (false, 0, 0, 0, false, 0) := by
        intro l; induction l with
        | nil => intro s0 hs0; exact hs0
        | cons x xs ihx =>
          intro s0 _; simp only [stepCheckList, List.foldl_cons]; exact ihx _ (stepCheckOne_shape C s0 x)
      exact hpres _ _ hst
    exact ih _ hnext

def runList (C : PCert) (gt : ℕ) (l : List (ℕ × ℕ × Bool)) (st : Bool × ℕ × ℕ) : Bool × ℕ × ℕ :=
  l.foldl (fun st e => if !st.1 then st else runStepBody C gt st.2.1 st.2.2 e.1 e.2.1 e.2.2) st

lemma runList_append (C : PCert) (gt : ℕ) (l1 l2 : List (ℕ × ℕ × Bool)) (st : Bool × ℕ × ℕ) :
    runList C gt (l1 ++ l2) st = runList C gt l2 (runList C gt l1 st) := by
  unfold runList; exact List.foldl_append

lemma runList_false (C : PCert) (gt : ℕ) (l : List (ℕ × ℕ × Bool)) (p n : ℕ) :
    (runList C gt l (false, p, n)).1 = false := by
  induction l generalizing p n with
  | nil => rfl
  | cons _ tl ih => simp only [runList, List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ih p n

lemma runStream_eq (C : PCert) (gt n s pos neg : ℕ) :
    (runStream C gt n s pos neg).1 = (runList C gt (decodeChunk n s) (true, pos, neg)).1 ∧
    ((runStream C gt n s pos neg).1 = true →
      runStream C gt n s pos neg = runList C gt (decodeChunk n s) (true, pos, neg)) := by
  induction n generalizing s pos neg with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ k ih =>
    simp only [runStream, decodeChunk, runList, List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hst : runStepBody C gt pos neg (((s &&& 1048575) >>> 11) &&& 255) (s &&& 1048575 &&& 2047)
      ((s &&& 1048575) >>> 19 == 1) with ⟨ok', pos', neg'⟩
    cases ok'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(runList_false C gt (decodeChunk k (s >>> 20)) pos' neg').symm, fun h => by simp at h⟩
    · simp only [↓reduceIte]; exact ih (s >>> 20) pos' neg'

lemma runChunks_eq_runList (C : PCert) (gt : ℕ) (cs : List (ℕ × ℕ)) (st : Bool × ℕ × ℕ) :
    (cs.foldl (fun st p => if st.1 then runStream C gt p.1 p.2 st.2.1 st.2.2 else st) st).1 =
      (runList C gt (decodeChunks cs) st).1 ∧
    ((cs.foldl (fun st p => if st.1 then runStream C gt p.1 p.2 st.2.1 st.2.2 else st) st).1 = true →
      cs.foldl (fun st p => if st.1 then runStream C gt p.1 p.2 st.2.1 st.2.2 else st) st =
        runList C gt (decodeChunks cs) st) := by
  induction cs generalizing st with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons p tl ih =>
    simp only [List.foldl_cons, decodeChunks, List.map_cons, List.flatten_cons, runList_append]
    rcases st with ⟨ok, pos, neg⟩
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hl : ∀ cs' : List (ℕ × ℕ),
          (cs'.foldl (fun st p => if st.1 then runStream C gt p.1 p.2 st.2.1 st.2.2 else st) (false, pos, neg)).1 = false := by
        intro cs'; induction cs' with
        | nil => rfl
        | cons _ t' iht => simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]; exact iht
      rw [hl tl]
      have hr : (runList C gt (decodeChunk p.1 p.2) (false, pos, neg)).1 = false :=
        runList_false C gt (decodeChunk p.1 p.2) pos neg
      rcases hrl : runList C gt (decodeChunk p.1 p.2) (false, pos, neg) with ⟨b, p', n'⟩
      rw [hrl] at hr; simp only at hr; subst hr
      rw [runList_false]; exact ⟨rfl, fun h => by simp at h⟩
    · simp only [↓reduceIte]
      have hstep := runStream_eq C gt p.1 p.2 pos neg
      cases h1 : (runStream C gt p.1 p.2 pos neg).1
      · have hr1 : (runList C gt (decodeChunk p.1 p.2) (true, pos, neg)).1 = false := hstep.1.symm.trans h1
        rcases hrl : runList C gt (decodeChunk p.1 p.2) (true, pos, neg) with ⟨b, p', n'⟩
        rw [hrl] at hr1; simp only at hr1; subst hr1
        rcases hrs : runStream C gt p.1 p.2 pos neg with ⟨b2, p2, n2⟩
        rw [hrs] at h1; simp only at h1; subst h1
        have hl : ∀ cs' : List (ℕ × ℕ),
            (cs'.foldl (fun st p => if st.1 then runStream C gt p.1 p.2 st.2.1 st.2.2 else st) (false, p2, n2)).1 = false := by
          intro cs'; induction cs' with
          | nil => rfl
          | cons _ t' iht => simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]; exact iht
        rw [hl tl, runList_false]; exact ⟨rfl, fun h => by simp at h⟩
      · rw [hstep.2 h1]; exact ih _

lemma runChunksBool_eq (C : PCert) (gt : ℕ) (cs : List (ℕ × ℕ)) :
    runChunksBool C gt cs = (runList C gt (decodeChunks cs) (true, 0, 0)).1 :=
  (runChunks_eq_runList C gt cs (true, 0, 0)).1

def evKey (C : PCert) (e : ℕ × ℕ × Bool) : ℕ × ℕ × ℕ :=
  (loExt C e.1 * e.2.1, e.1, e.2.1)

def lexLt (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

lemma lexLt_trans {a b c : ℕ × ℕ × ℕ} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  unfold lexLt at *; omega

lemma stepCheckList_cons (C : PCert) (a : ℕ × ℕ × Bool) (tl : List (ℕ × ℕ × Bool))
    (st : Bool × ℕ × ℕ × ℕ × Bool × ℕ) :
    stepCheckList C (a :: tl) st = stepCheckList C tl (stepCheckOne C st a) := rfl

lemma stepCheckList_ok_props (C : PCert) (hu : 2 ≤ C.uMax) (l : List (ℕ × ℕ × Bool))
    (prevM prevBi prevJ : ℕ) (prevChk : Bool) (cnt : ℕ)
    (hok : (stepCheckList C l (true, prevM, prevBi, prevJ, prevChk, cnt)).1 = true) :
    (∀ e ∈ l, e.1 < nBExt C ∧ 1 ≤ e.2.1 ∧ loExt C e.1 * e.2.1 ≤ C.uSwHi) ∧
    (stepCheckList C l (true, prevM, prevBi, prevJ, prevChk, cnt)).2.2.2.2.2 = cnt + l.length ∧
    l.Pairwise (fun a b => lexLt (evKey C a) (evKey C b)) ∧
    (∀ e ∈ l, prevM ≠ 0 → lexLt (prevM, prevBi, prevJ) (evKey C e)) ∧
    (∀ (i : ℕ) (hi1 : i + 1 < l.length),
      loExt C (l[i]'(by omega)).1 * (l[i]'(by omega)).2.1 <
        loExt C (l[i + 1]'hi1).1 * (l[i + 1]'hi1).2.1 →
      (l[i]'(by omega)).2.2 = true) ∧
    (l ≠ [] → prevM ≠ 0 → prevM < loExt C (l.head!).1 * (l.head!).2.1 → prevChk = true) ∧
    (∀ hne : l ≠ [], (l.getLast hne).2.2 =
      (stepCheckList C l (true, prevM, prevBi, prevJ, prevChk, cnt)).2.2.2.2.1) := by
  induction l generalizing prevM prevBi prevJ prevChk cnt with
  | nil =>
    refine ⟨by simp, by simp [stepCheckList], List.Pairwise.nil, by simp,
      fun i hi => by simp at hi, fun h => by simp at h, fun h => by simp at h⟩
  | cons a tl ih =>
    rw [stepCheckList_cons] at hok ⊢
    dsimp only [stepCheckOne] at hok ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    set validA := decide (a.1 < nBExt C) && decide (1 ≤ a.2.1) && decide (loExt C a.1 * a.2.1 ≤ C.uSwHi)
    set ordA :=
      if prevM == 0 then true
      else if prevM < loExt C a.1 * a.2.1 then prevChk
      else if prevM == loExt C a.1 * a.2.1 then (!prevChk) && ((prevBi < a.1) || (prevBi == a.1 && prevJ < a.2.1))
      else false
    have hnotbad : (!validA || !ordA) = false := by
      by_contra h
      have ht : (!validA || !ordA) = true := by
        cases hb : (!validA || !ordA) with
        | true => rfl
        | false => exact absurd hb h
      rw [if_pos ht, stepCheckList_false0] at hok; simp at hok
    rw [if_neg (by rw [hnotbad]; decide)] at hok ⊢
    have hvo : validA = true ∧ ordA = true := by
      cases hv : validA <;> cases ho : ordA <;> simp [hv, ho] at hnotbad ⊢
    have hvalidA : a.1 < nBExt C ∧ 1 ≤ a.2.1 ∧ loExt C a.1 * a.2.1 ≤ C.uSwHi := by
      have hv := hvo.1; simp only [validA, Bool.and_eq_true, decide_eq_true_eq] at hv; exact ⟨hv.1.1, hv.1.2, hv.2⟩
    have hordA : ordA = true := hvo.2
    have ha_gt : prevM ≠ 0 → lexLt (prevM, prevBi, prevJ) (evKey C a) := by
      intro hpm; have hord' := hordA; dsimp only [ordA] at hord'
      rw [if_neg (by simp [hpm])] at hord'; dsimp only [lexLt, evKey]
      by_cases hlt : prevM < loExt C a.1 * a.2.1
      · exact Or.inl hlt
      · rw [if_neg hlt] at hord'
        by_cases heq : prevM = loExt C a.1 * a.2.1
        · rw [if_pos (by simp [heq])] at hord'
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord'
          exact Or.inr ⟨heq, hord'.2⟩
        · rw [if_neg (by simp [heq])] at hord'; simp at hord'
    have ha_chk : prevM ≠ 0 → prevM < loExt C a.1 * a.2.1 → prevChk = true := by
      intro hpm hlt; have hord' := hordA; dsimp only [ordA] at hord'
      rw [if_neg (by simp [hpm]), if_pos hlt] at hord'; exact hord'
    have hma_ne : loExt C a.1 * a.2.1 ≠ 0 := by
      have := loExt_ge_two C a.1 hu; have := hvalidA.2.1; nlinarith
    have ih_res := ih (loExt C a.1 * a.2.1) a.1 a.2.1 a.2.2 (cnt + 1) hok
    rcases ih_res with ⟨hval_tl, hcnt_tl, hpw_tl, hgt_tl, hstep_tl, hhd_tl, hlast_tl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases List.mem_cons.mp he with rfl | hmem; exact hvalidA; exact hval_tl e hmem
    · simp only [List.length_cons]; rw [hcnt_tl]; omega
    · exact List.Pairwise.cons (fun b hb => hgt_tl b hb hma_ne) hpw_tl
    · intro e he hpm; rcases List.mem_cons.mp he with rfl | hmem
      · exact ha_gt hpm
      · exact lexLt_trans (ha_gt hpm) (hgt_tl e hmem hma_ne)
    · intro i hi1 hlt
      cases i with
      | zero => cases tl with | nil => simp at hi1 | cons b tl' => exact hhd_tl (List.cons_ne_nil _ _) hma_ne hlt
      | succ k => exact hstep_tl k (by simp at hi1; omega) hlt
    · intro _ hpm hlt; exact ha_chk hpm hlt
    · intro _; cases tl with | nil => rfl | cons b tl' => simp only [List.getLast_cons (List.cons_ne_nil b tl')]; exact hlast_tl (List.cons_ne_nil b tl')

def evPair (e : ℕ × ℕ × Bool) : ℕ × ℕ := (e.1, e.2.1)

def evTerm (C : PCert) (gt : ℕ) (e : ℕ × ℕ × Bool) : ℝ :=
  let di := (gt >>> ((e.2.1 % pOf C.nD) <<< 2)) &&& 15
  ((wExt C e.1 di : ℝ) - (wExtPrev C e.1 di : ℝ)) * ((SINV / e.2.1 : ℕ) : ℝ)

lemma runList_cons (C : PCert) (gt : ℕ) (e : ℕ × ℕ × Bool) (tl : List (ℕ × ℕ × Bool))
    (st : Bool × ℕ × ℕ) :
    runList C gt (e :: tl) st =
      runList C gt tl (if !st.1 then st else runStepBody C gt st.2.1 st.2.2 e.1 e.2.1 e.2.2) := rfl

lemma runList_inv (C : PCert) (gt : ℕ) (l : List (ℕ × ℕ × Bool)) (pos neg : ℕ)
    (hok : (runList C gt l (true, pos, neg)).1 = true) :
    ((runList C gt l (true, pos, neg)).2.1 : ℝ) - ((runList C gt l (true, pos, neg)).2.2 : ℝ) =
      ((pos : ℝ) - (neg : ℝ)) + (l.map (evTerm C gt)).sum ∧
    (∀ hne : l ≠ [], (l.getLast hne).2.2 = true →
      (threshAt C (loExt C (l.getLast hne).1 * (l.getLast hne).2.1) : ℝ) ≤
        ((runList C gt l (true, pos, neg)).2.1 : ℝ) - ((runList C gt l (true, pos, neg)).2.2 : ℝ)) := by
  induction l generalizing pos neg with
  | nil => exact ⟨by simp [runList], fun h => by simp at h⟩
  | cons a tl ih =>
    rw [runList_cons] at hok ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    dsimp only [runStepBody] at hok ⊢
    set di := (gt >>> ((a.2.1 % pOf C.nD) <<< 2)) &&& 15
    set w := wExt C a.1 di
    set wp := wExtPrev C a.1 di
    set pn := if w == wp then (pos, neg) else (pos + w * (SINV / a.2.1), neg + wp * (SINV / a.2.1))
    have hnotfail : (a.2.2 && decide (pn.1 < pn.2 + threshAt C (loExt C a.1 * a.2.1))) = false := by
      by_contra h
      have ht : (a.2.2 && decide (pn.1 < pn.2 + threshAt C (loExt C a.1 * a.2.1))) = true := by
        cases hb : (a.2.2 && decide (pn.1 < pn.2 + threshAt C (loExt C a.1 * a.2.1))) with
        | true => rfl
        | false => exact absurd hb h
      rw [if_pos ht, runList_false] at hok; simp at hok
    rw [if_neg (by rw [hnotfail]; decide)] at hok ⊢
    have hstep_diff : (pn.1 : ℝ) - (pn.2 : ℝ) = ((pos : ℝ) - (neg : ℝ)) + evTerm C gt a := by
      dsimp only [evTerm, pn, w, wp, di]
      split_ifs with heq
      · simp only [beq_iff_eq] at heq; rw [heq]; ring
      · push_cast; ring
    have ih_res := ih pn.1 pn.2 hok
    constructor
    · rw [ih_res.1, hstep_diff, List.map_cons, List.sum_cons]; ring
    · intro _ hlast
      cases tl with
      | nil =>
        simp only [List.getLast_singleton] at hlast ⊢
        simp only [hlast, Bool.true_and, decide_eq_false_iff_not, not_lt] at hnotfail
        simp only [runList, List.foldl_nil]
        have hnatR : (pn.2 : ℝ) + (threshAt C (loExt C a.1 * a.2.1) : ℝ) ≤ (pn.1 : ℝ) := by exact_mod_cast hnotfail
        linarith
      | cons b tl' =>
        simp only [List.getLast_cons (List.cons_ne_nil b tl')] at hlast ⊢
        exact ih_res.2 (List.cons_ne_nil b tl') hlast

lemma runList_append_ok (C : PCert) (gt : ℕ) (l1 l2 : List (ℕ × ℕ × Bool)) (st : Bool × ℕ × ℕ)
    (hok : (runList C gt (l1 ++ l2) st).1 = true) : (runList C gt l1 st).1 = true := by
  rw [runList_append] at hok
  cases h : (runList C gt l1 st).1
  · rcases h1 : runList C gt l1 st with ⟨b, p, n⟩
    rw [h1] at h; simp only at h; subst h; rw [h1, runList_false] at hok; simp at hok
  · rfl

lemma head_dropWhile_eq_false {α : Type*} (p : α → Bool)
    (l : List α) (s0 : α) (stl : List α) (h : l.dropWhile p = s0 :: stl) : p s0 = false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.dropWhile_cons] at h
    split_ifs at h with hx
    · exact ih h
    · injection h with hxs; subst hxs; exact Bool.eq_false_iff.mpr hx

lemma takeWhile_eq_filter_of_pairwise (C : PCert) (u : ℕ) (l : List (ℕ × ℕ × Bool))
    (hpw : l.Pairwise (fun a b => loExt C a.1 * a.2.1 ≤ loExt C b.1 * b.2.1)) :
    l.takeWhile (fun e => decide (loExt C e.1 * e.2.1 ≤ u)) =
      l.filter (fun e => decide (loExt C e.1 * e.2.1 ≤ u)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.takeWhile_cons, List.filter_cons]
    have ⟨hx_le, hxs_pw⟩ := List.pairwise_cons.mp hpw
    split_ifs with hx
    · exact congrArg (x :: ·) (ih hxs_pw)
    · symm; rw [List.filter_eq_nil_iff]; intro y hy
      have hxy := hx_le y hy; simp only [decide_eq_true_eq] at hx ⊢; omega

lemma list_getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) (heq : l₁ = l₂) : l₁.getLast h1 = l₂.getLast h2 := by
  subst heq; rfl

lemma covProp_of_sweep {C : PCert} (hD : ValidND C.nD)
    (hu : 2 ≤ C.uMax) (hsw : C.uMax ≤ C.uSwHi) (hov_le : C.minCovOv ≤ C.den * SINV)
    (cs : List (ℕ × ℕ)) (hchk : checkChunks C cs = true)
    (hrun : ∀ gi < C.nD, runChunksBool C (gTabP C.nD gi) cs = true) : CovProp C := by
  let ev := decodeChunks cs
  have hst_ok : (stepCheckList C ev (true, 0, 0, 0, false, 0)).1 = true ∧
      (stepCheckList C ev (true, 0, 0, 0, false, 0)).2.2.2.2.1 = true ∧
      (stepCheckList C ev (true, 0, 0, 0, false, 0)).2.2.2.2.2 = expectedCount C := by
    unfold checkChunks at hchk; dsimp only at hchk
    rw [foldl_stepCheckList_flatten C cs (true, 0, 0, 0, false, 0) (Or.inl rfl)] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
  let E : Finset (ℕ × ℕ) :=
    (range (nBExt C)).biUnion fun bi => (Icc 1 (C.uSwHi / loExt C bi)).image fun j => (bi, j)
  have hEmem : ∀ bi j, (bi, j) ∈ E ↔ bi < nBExt C ∧ 1 ≤ j ∧ j ≤ C.uSwHi / loExt C bi := by
    intro bi j; simp only [E, mem_biUnion, mem_range, mem_image, mem_Icc, Prod.mk.injEq]
    exact ⟨fun ⟨bi', hbi', j', ⟨hj1, hj2⟩, h1, h2⟩ => h1 ▸ h2 ▸ ⟨hbi', hj1, hj2⟩,
           fun ⟨hbi, hj1, hj2⟩ => ⟨bi, hbi, j, ⟨hj1, hj2⟩, rfl, rfl⟩⟩
  have hEcard : E.card = expectedCount C := by
    unfold E expectedCount; rw [Finset.card_biUnion]
    · have hsum : ∑ bi ∈ range (nBExt C), ((Icc 1 (C.uSwHi / loExt C bi)).image fun j => (bi, j)).card =
          ∑ bi ∈ range (nBExt C), C.uSwHi / loExt C bi := by
        apply Finset.sum_congr rfl; intro bi _
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Icc]
        exact Nat.add_sub_cancel (C.uSwHi / loExt C bi) 1
      rw [hsum]
      have hfold : ∀ m : ℕ, (List.range m).foldl (fun acc bi => acc + C.uSwHi / loExt C bi) 0 =
          ∑ bi ∈ range m, C.uSwHi / loExt C bi := by
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
      exact (hfold (nBExt C)).symm
    · intro b1 _ b2 _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
        exact hne (Prod.mk.inj heq).1.symm
  obtain ⟨hval, hlen, hpw, _, hstep, _, hlast⟩ := stepCheckList_ok_props C hu ev 0 0 0 false 0 hst_ok.1
  have hnodup : (ev.map evPair).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hpw.imp fun h heq => by
      dsimp only [evPair] at heq; dsimp only [lexLt, evKey] at h
      rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2] at h; omega
  have hsub : (ev.map evPair).toFinset ⊆ E := by
    intro p hp; rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨e, he, hp_eq⟩ := hp; obtain ⟨hbi, hj1, hm⟩ := hval e he; rw [← hp_eq]
    exact (hEmem e.1 e.2.1).mpr ⟨hbi, hj1,
      (Nat.le_div_iff_mul_le (by have := loExt_ge_two C e.1 hu; omega)).mpr (by rw [Nat.mul_comm]; exact hm)⟩
  have hfin : (ev.map evPair).toFinset = E := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hEcard]
    have hcnt := hst_ok.2.2; rw [hlen, zero_add] at hcnt; omega
  have hmono : ev.Pairwise (fun a b => loExt C a.1 * a.2.1 ≤ loExt C b.1 * b.2.1) :=
    hpw.imp fun h => by dsimp only [lexLt, evKey] at h; omega
  have hlast_all : ∀ hne : ev ≠ [], (ev.getLast hne).2.2 = true := fun hne => (hlast hne).trans hst_ok.2.1
  have hcore : ∀ gi < C.nD, ∀ u, 2 ≤ u → u ≤ C.uSwHi →
      (threshAt C u : ℝ) ≤
        ∑ j ∈ Icc 1 (u / 2),
          ((if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0 : ℕ) : ℝ) *
            ((SINV / j : ℕ) : ℝ) := by
    intro gi hgi u hu2 huHi
    let gt := gTabP C.nD gi
    have hrun_ok : (runList C gt ev (true, 0, 0)).1 = true := by
      have := hrun gi hgi; rw [runChunksBool_eq] at this; exact this
    let p : (ℕ × ℕ × Bool) → Bool := fun e => decide (loExt C e.1 * e.2.1 ≤ u)
    let pref := ev.takeWhile p
    let suff := ev.dropWhile p
    have hsplit : pref ++ suff = ev := List.takeWhile_append_dropWhile
    have hpref_ok : (runList C gt pref (true, 0, 0)).1 = true :=
      runList_append_ok C gt pref suff (true, 0, 0) (by rw [hsplit]; exact hrun_ok)
    have hpref_ne : pref ≠ [] := by
      have h01 : (0, 1) ∈ E := (hEmem 0 1).mpr
        ⟨by unfold nBExt nBOf; omega, le_refl 1, by rw [loExt_zero C]; omega⟩
      rw [← hfin, List.mem_toFinset, List.mem_map] at h01
      obtain ⟨e, he, hpair⟩ := h01
      have hpe : p e = true := by
        simp only [p, decide_eq_true_eq]
        rw [(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2, loExt_zero C]; omega
      intro hemp
      have hmem_suff : e ∈ suff := by
        have : e ∈ pref ++ suff := by rw [hsplit]; exact he
        rw [hemp, List.nil_append] at this; exact this
      cases hs : suff with
      | nil => rw [hs] at hmem_suff; simp at hmem_suff
      | cons s0 stl =>
        have hs0_false : p s0 = false := head_dropWhile_eq_false p ev s0 stl hs
        have hs0_le_e : loExt C s0.1 * s0.2.1 ≤ loExt C e.1 * e.2.1 := by
          have hall : ev = s0 :: stl := by rw [← hsplit, hemp, List.nil_append, hs]
          rw [hall] at hmono he
          rcases List.mem_cons.mp he with rfl | htl
          · exact le_refl _
          · exact (List.pairwise_cons.mp hmono).1 e htl
        simp only [p, decide_eq_false_iff_not, not_le] at hs0_false
        simp only [p, decide_eq_true_eq] at hpe; omega
    have hpref_last : (pref.getLast hpref_ne).2.2 = true := by
      have hlen_pos : 0 < pref.length := List.length_pos_of_ne_nil hpref_ne
      cases hs : suff with
      | nil =>
        have hall : pref = ev := by rw [← hsplit, hs, List.append_nil]
        have hne_all : ev ≠ [] := by rw [← hall]; exact hpref_ne
        rw [list_getLast_eq_of_eq hpref_ne hne_all hall]; exact hlast_all hne_all
      | cons s0 stl =>
        have hidx_lt : pref.length < ev.length := by
          rw [← hsplit, hs, List.length_append, List.length_cons]; omega
        have hlast_eq : pref.getLast hpref_ne = ev[pref.length - 1]'(by omega) := by
          rw [List.getLast_eq_getElem]
          have hget : (pref ++ suff)[pref.length - 1]'(by rw [hsplit]; omega) =
              pref[pref.length - 1]'(by omega) := List.getElem_append_left (by omega)
          simpa [hsplit] using hget.symm
        have hs0_eq : s0 = ev[pref.length]'hidx_lt := by
          have hget : (pref ++ (s0 :: stl))[pref.length]'(by rw [← hs, hsplit]; exact hidx_lt) =
              (s0 :: stl)[pref.length - pref.length]'(by simp) := List.getElem_append_right (le_refl pref.length)
          have hget0 : (pref ++ (s0 :: stl))[pref.length]'(by rw [← hs, hsplit]; exact hidx_lt) = s0 := by simp [hget]
          have heq_list : pref ++ (s0 :: stl) = ev := by rw [← hs, hsplit]
          simpa [heq_list] using hget0.symm
        have hlast_le : loExt C (pref.getLast hpref_ne).1 * (pref.getLast hpref_ne).2.1 ≤ u :=
          of_decide_eq_true (List.mem_takeWhile_imp (p := p) (l := ev) (List.getLast_mem hpref_ne))
        have hs0_gt : u < loExt C s0.1 * s0.2.1 := by
          simpa [p] using head_dropWhile_eq_false p ev s0 stl hs
        rw [hlast_eq]
        have hstep_app := hstep (pref.length - 1) (by omega)
        have hlt_m : loExt C (ev[pref.length - 1]'(by omega)).1 * (ev[pref.length - 1]'(by omega)).2.1 <
            loExt C (ev[pref.length - 1 + 1]'(by omega)).1 * (ev[pref.length - 1 + 1]'(by omega)).2.1 := by
          rw [← hlast_eq]
          have hidx_eq : ev[pref.length - 1 + 1]'(by omega) = ev[pref.length]'hidx_lt := by
            congr 1; omega
          rw [hidx_eq, ← hs0_eq]; omega
        exact hstep_app hlt_m
    have hlast_le_u : loExt C (pref.getLast hpref_ne).1 * (pref.getLast hpref_ne).2.1 ≤ u :=
      of_decide_eq_true (List.mem_takeWhile_imp (p := p) (l := ev) (List.getLast_mem hpref_ne))
    have hthresh_le : threshAt C u ≤ threshAt C (loExt C (pref.getLast hpref_ne).1 * (pref.getLast hpref_ne).2.1) := by
      unfold threshAt; split_ifs <;> first | exact le_refl _ | exact hov_le | omega
    have hinv := runList_inv C gt pref 0 0 hpref_ok
    have hsum_ge : (threshAt C u : ℝ) ≤ (pref.map (evTerm C gt)).sum := by
      have h1 := hinv.2 hpref_ne hpref_last
      rw [hinv.1] at h1; simp only [Nat.cast_zero, sub_self, zero_add] at h1
      have hthR : (threshAt C u : ℝ) ≤
          (threshAt C (loExt C (pref.getLast hpref_ne).1 * (pref.getLast hpref_ne).2.1) : ℝ) := by exact_mod_cast hthresh_le
      linarith
    have hpref_eq_filter : pref = ev.filter p := takeWhile_eq_filter_of_pairwise C u ev hmono
    have hpref_nodup : (pref.map evPair).Nodup := by
      rw [hpref_eq_filter]; exact hnodup.sublist ((List.filter_sublist).map evPair)
    have hpref_finset : (pref.map evPair).toFinset = E.filter (fun q => loExt C q.1 * q.2 ≤ u) := by
      ext q; rw [List.mem_toFinset, mem_filter, ← hfin, List.mem_toFinset, hpref_eq_filter]
      simp only [List.mem_map, List.mem_filter, p, decide_eq_true_eq]
      exact ⟨fun ⟨e, ⟨he, hle⟩, hq⟩ => hq ▸ ⟨⟨e, he, rfl⟩, hle⟩,
             fun ⟨⟨e, he, hq⟩, hle⟩ => ⟨e, ⟨he, by rw [← hq] at hle; exact hle⟩, hq⟩⟩
    let F : ℕ × ℕ → ℝ := fun q =>
      ((wExt C q.1 (gcdIdxP C.nD (q.2 * divAt gi)) : ℝ) -
        (wExtPrev C q.1 (gcdIdxP C.nD (q.2 * divAt gi)) : ℝ)) * ((SINV / q.2 : ℕ) : ℝ)
    have hsum_fin : (pref.map (evTerm C gt)).sum =
        ∑ q ∈ E.filter (fun q => loExt C q.1 * q.2 ≤ u), F q := by
      rw [← hpref_finset, List.sum_toFinset _ hpref_nodup, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      unfold evTerm F evPair gt; rw [gTabP_eq_gcdIdxP_mul hD hgi e.2.1]; rfl
    let bTop : ℕ → ℕ := fun j => if u / j ≤ C.uMax then bandOf (u / j) else nBOf C.uMax
    have hfilt_eq : E.filter (fun q => loExt C q.1 * q.2 ≤ u) =
        (Icc 1 (u / 2)).biUnion fun j => (range (bTop j + 1)).image fun bi => (bi, j) := by
      ext ⟨bi, j⟩
      simp only [mem_filter, hEmem, mem_biUnion, mem_Icc, mem_image, mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hbi, hj1, _⟩, hle⟩
        have hlo2 : 2 ≤ loExt C bi := loExt_ge_two C bi hu
        have hj_hi : j ≤ u / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        have ht2 : 2 ≤ u / j := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        have hlo_le_t : loExt C bi ≤ u / j := (Nat.le_div_iff_mul_le (by omega)).mpr hle
        refine ⟨j, ⟨hj1, hj_hi⟩, bi, ?_, rfl, rfl⟩
        dsimp only [bTop]; split_ifs with htMax
        · have hbi_lt : bi < nBOf C.uMax := by
            by_contra hge; unfold loExt at hlo_le_t; rw [if_neg hge] at hlo_le_t; omega
          unfold loExt at hlo_le_t; rw [if_pos hbi_lt] at hlo_le_t
          have := (loOf_le_iff ht2).mp hlo_le_t; omega
        · unfold nBExt at hbi; omega
      · rintro ⟨j', ⟨hj1, hj_hi⟩, bi', hbi', rfl, rfl⟩
        have ht2 : 2 ≤ u / j' := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hbi_ext : bi' < nBExt C := by
          dsimp only [bTop] at hbi'; unfold nBExt; split_ifs at hbi' with htMax
          · have := bandOf_lt ht2 htMax; omega
          · omega
        have hlo_le_t : loExt C bi' ≤ u / j' := by
          dsimp only [bTop] at hbi'; split_ifs at hbi' with htMax
          · have hlt : bi' < nBOf C.uMax := by have := bandOf_lt ht2 htMax; omega
            unfold loExt; rw [if_pos hlt]; exact (loOf_le_iff ht2).mpr (by omega)
          · unfold loExt; split_ifs with hlt
            · have := loExt_le_uMax_of_lt hu hlt; unfold loExt at this; rw [if_pos hlt] at this; omega
            · omega
        have hmul : loExt C bi' * j' ≤ u := (Nat.le_div_iff_mul_le (by omega)).mp hlo_le_t
        have hj_div : j' ≤ C.uSwHi / loExt C bi' :=
          (Nat.le_div_iff_mul_le (by have := loExt_ge_two C bi' hu; omega)).mpr (by rw [Nat.mul_comm]; omega)
        exact ⟨⟨hbi_ext, hj1, hj_div⟩, hmul⟩
    have hbiUnion_eq :
        ∑ q ∈ E.filter (fun q => loExt C q.1 * q.2 ≤ u), F q =
        ∑ j ∈ Icc 1 (u / 2),
          ((if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0 : ℕ) : ℝ) *
            ((SINV / j : ℕ) : ℝ) := by
      rw [hfilt_eq, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro j hj
        have hjIcc := mem_Icc.mp hj
        have ht2 : 2 ≤ u / j := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        have htele : ∀ K : ℕ, ∀ di : ℕ,
            ∑ bi ∈ range (K + 1), ((wExt C bi di : ℝ) - (wExtPrev C bi di : ℝ)) = (wExt C K di : ℝ) := by
          intro K di; induction K with
          | zero => simp [wExtPrev]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            have hprev : wExtPrev C (m + 1) di = wExt C m di := by unfold wExtPrev; simp
            rw [hprev]; ring
        have hfact : ∑ bi ∈ range (bTop j + 1), F (bi, j) =
            (∑ bi ∈ range (bTop j + 1),
              ((wExt C bi (gcdIdxP C.nD (j * divAt gi)) : ℝ) -
                (wExtPrev C bi (gcdIdxP C.nD (j * divAt gi)) : ℝ))) * ((SINV / j : ℕ) : ℝ) := by
          rw [Finset.sum_mul]
        rw [hfact, htele]; congr 1
        dsimp only [bTop]; split_ifs with htMax
        · unfold wExt; rw [if_pos (bandOf_lt ht2 htMax)]
        · unfold wExt; rw [if_neg (by omega)]
      · intro j1 _ j2 _ hne
        exact Finset.disjoint_left.mpr fun q h1 h2 => by
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
          exact hne (Prod.mk.inj heq).2.symm
    linarith
  refine ⟨?_, ?_⟩
  · intro gi hgi u hu2 huMax
    have h1 := hcore gi hgi u hu2 (le_trans huMax hsw)
    unfold threshAt at h1; rw [if_pos huMax] at h1
    have hcong : ∑ j ∈ Icc 1 (u / 2),
        ((if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0 : ℕ) : ℝ) *
          ((SINV / j : ℕ) : ℝ) =
        ((∑ j ∈ Icc 1 (u / 2), wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) * (SINV / j) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro j _
      rw [if_pos (le_trans (Nat.div_le_self u j) huMax), Nat.cast_mul]
    rw [hcong] at h1; exact_mod_cast h1
  · intro gi hgi u huGt huHi
    have h1 := hcore gi hgi u (by omega) huHi
    unfold threshAt at h1; rw [if_neg (by omega : ¬ u ≤ C.uMax)] at h1
    have hcong : ∑ j ∈ Icc 1 (u / 2),
        ((if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0 : ℕ) : ℝ) *
          ((SINV / j : ℕ) : ℝ) =
        ((∑ j ∈ Icc 1 (u / 2),
          (if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0) *
            (SINV / j) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro j _; rw [Nat.cast_mul]
    rw [hcong] at h1; exact_mod_cast h1

-- Connect `CovProp C` to multiples of any `b`
def multsOf (n b : ℕ) : Finset ℕ := (Icc 1 (n / b)).image (fun j => j * b)

lemma multsOf_sub {n b : ℕ} (hb : 1 ≤ b) : multsOf n b ⊆ Icc 1 n := by
  intro m hm; rw [multsOf, mem_image] at hm; obtain ⟨j, hj, rfl⟩ := hm; rw [mem_Icc] at hj
  exact mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega),
    le_trans (Nat.mul_le_mul_right b hj.2) (Nat.div_mul_le_self n b)⟩

lemma multsOf_disj {n : ℕ} {S : Finset ℕ}
    (hS : ∀ a ∈ S, 1 ≤ a) (hp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → n < Nat.lcm a b) :
    (S : Set ℕ).PairwiseDisjoint (multsOf n) := by
  intro a ha b hb hab; change Disjoint (multsOf n a) (multsOf n b); rw [Finset.disjoint_left]
  intro m hma hmb; rw [multsOf, mem_image] at hma hmb
  obtain ⟨ja, hja, rfl⟩ := hma; obtain ⟨jb, hjb, hEq⟩ := hmb; rw [mem_Icc] at hja hjb
  have hpos : 0 < ja * a := Nat.mul_pos (by omega) (hS a ha)
  have hle : ja * a ≤ n := le_trans (Nat.mul_le_mul_right a hja.2) (Nat.div_mul_le_self n a)
  have hdvd : Nat.lcm a b ∣ ja * a := Nat.lcm_dvd (dvd_mul_left a ja) (hEq ▸ dvd_mul_left b jb)
  have := Nat.le_of_dvd hpos hdvd; have := hp a ha b hb hab; omega

lemma cov_main_le {C : PCert} (hD : ValidND C.nD) (hden : 0 < C.den) (hcov : CovProp C)
    {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (huMax : 2 * n / b ≤ C.uMax) :
    (1 : ℝ) / (b : ℝ) ≤ ∑ m ∈ multsOf n b, W C n m := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hdenR : (0 : ℝ) < C.den := by exact_mod_cast hden
  have hu2 : 2 ≤ 2 * n / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hq : n / b = (2 * n / b) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm b 2, Nat.mul_div_mul_left n b (by omega)]
  have hinj : Set.InjOn (fun j : ℕ => j * b) (Icc 1 (n / b)) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < b) h
  rw [multsOf, Finset.sum_image hinj, hq]
  have hcov_nat := hcov.1 (gcdIdxP C.nD b) (gcdIdxP_lt hD b) (2 * n / b) hu2 huMax
  have hcovR : (C.den : ℝ) * (SINV : ℝ) ≤
      ∑ j ∈ Icc 1 ((2 * n / b) / 2),
        (wInt C (bandOf ((2 * n / b) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD b))) : ℝ) *
          ((SINV / j : ℕ) : ℝ) := by
    have : ((C.den * SINV : ℕ) : ℝ) ≤
        ((∑ j ∈ Icc 1 ((2 * n / b) / 2),
          wInt C (bandOf ((2 * n / b) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD b))) *
            (SINV / j) : ℕ) : ℝ) := by exact_mod_cast hcov_nat
    rw [Nat.cast_sum] at this; simp only [Nat.cast_mul] at this; exact this
  have hterm : ∀ j ∈ Icc 1 ((2 * n / b) / 2),
      (wInt C (bandOf ((2 * n / b) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD b))) : ℝ) *
        ((SINV / j : ℕ) : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (b : ℝ)) ≤ W C n (j * b) := by
    intro j hj; rw [mem_Icc] at hj
    have hj_pos : 0 < j := by omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj_pos
    have hdiv_eq : 2 * n / (j * b) = (2 * n / b) / j := by rw [Nat.mul_comm j b, Nat.div_div_eq_div_mul]
    have ht2 : 2 ≤ 2 * n / (j * b) := by rw [hdiv_eq]; exact (Nat.le_div_iff_mul_le hj_pos).mpr (by omega)
    have htMax : 2 * n / (j * b) ≤ C.uMax := by rw [hdiv_eq]; exact le_trans (Nat.div_le_self _ j) huMax
    have hgcd : gcdIdxP C.nD (j * b) = gcdIdxP C.nD (j * divAt (gcdIdxP C.nD b)) := gcdIdxP_mul_eq hD j b
    unfold W; rw [if_pos ⟨ht2, htMax⟩, hdiv_eq, hgcd]
    have hfl : ((SINV / j : ℕ) : ℝ) ≤ (SINV : ℝ) / (j : ℝ) := by
      rw [le_div_iff₀ hjR]; exact_mod_cast Nat.div_mul_le_self SINV j
    have h1 := mul_le_mul_of_nonneg_left hfl
      (Nat.cast_nonneg (wInt C (bandOf ((2 * n / b) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD b)))))
    have h2 := div_le_div_of_nonneg_right h1
      (show (0 : ℝ) ≤ (C.den : ℝ) * (SINV : ℝ) * (b : ℝ) by norm_num [SINV]; positivity)
    have heq : (wInt C (bandOf ((2 * n / b) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD b))) : ℝ) *
        ((SINV : ℝ) / (j : ℝ)) / ((C.den : ℝ) * (SINV : ℝ) * (b : ℝ)) =
        (wInt C (bandOf ((2 * n / b) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD b))) : ℝ) /
          ((C.den : ℝ) * ((j * b : ℕ) : ℝ)) := by
      push_cast; field_simp [hjR.ne', hbR.ne', hdenR.ne', (show (SINV : ℝ) ≠ 0 by norm_num [SINV])]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_div] at hsum
  have hdiv := div_le_div_of_nonneg_right hcovR
    (show (0 : ℝ) ≤ (C.den : ℝ) * (SINV : ℝ) * (b : ℝ) by norm_num [SINV]; positivity)
  have hlhs : (C.den : ℝ) * (SINV : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (b : ℝ)) = (1 : ℝ) / (b : ℝ) := by
    field_simp [hbR.ne', hdenR.ne', (show (SINV : ℝ) ≠ 0 by norm_num [SINV])]
  linarith

lemma cov_ov_le {C : PCert} (hD : ValidND C.nD) (hden : 0 < C.den) (hcov : CovProp C)
    {n a : ℕ} (ha : 1 ≤ a) (_han : a ≤ n) (huGt : C.uMax < 2 * n / a) (huHi : 2 * n / a ≤ C.uSwHi) :
    (C.minCovOv : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (a : ℝ)) ≤ ∑ m ∈ multsOf n a, W C n m := by
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hdenR : (0 : ℝ) < C.den := by exact_mod_cast hden
  have hq : n / a = (2 * n / a) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm a 2, Nat.mul_div_mul_left n a (by omega)]
  have hinj : Set.InjOn (fun j : ℕ => j * a) (Icc 1 (n / a)) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) h
  rw [multsOf, Finset.sum_image hinj, hq]
  have hcov_nat := hcov.2 (gcdIdxP C.nD a) (gcdIdxP_lt hD a) (2 * n / a) huGt huHi
  have hcovR : (C.minCovOv : ℝ) ≤
      ∑ j ∈ Icc 1 ((2 * n / a) / 2),
        ((if (2 * n / a) / j ≤ C.uMax then
            wInt C (bandOf ((2 * n / a) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD a))) else 0 : ℕ) : ℝ) *
          ((SINV / j : ℕ) : ℝ) := by
    have : (C.minCovOv : ℝ) ≤
        ((∑ j ∈ Icc 1 ((2 * n / a) / 2),
          (if (2 * n / a) / j ≤ C.uMax then
            wInt C (bandOf ((2 * n / a) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD a))) else 0) *
            (SINV / j) : ℕ) : ℝ) := by exact_mod_cast hcov_nat
    rw [Nat.cast_sum] at this; simp only [Nat.cast_mul] at this; exact this
  have hterm : ∀ j ∈ Icc 1 ((2 * n / a) / 2),
      ((if (2 * n / a) / j ≤ C.uMax then
          wInt C (bandOf ((2 * n / a) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD a))) else 0 : ℕ) : ℝ) *
        ((SINV / j : ℕ) : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (a : ℝ)) ≤ W C n (j * a) := by
    intro j hj; rw [mem_Icc] at hj
    have hj_pos : 0 < j := by omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj_pos
    have hdiv_eq : 2 * n / (j * a) = (2 * n / a) / j := by rw [Nat.mul_comm j a, Nat.div_div_eq_div_mul]
    have ht2 : 2 ≤ 2 * n / (j * a) := by rw [hdiv_eq]; exact (Nat.le_div_iff_mul_le hj_pos).mpr (by omega)
    have hgcd : gcdIdxP C.nD (j * a) = gcdIdxP C.nD (j * divAt (gcdIdxP C.nD a)) := gcdIdxP_mul_eq hD j a
    by_cases htMax : (2 * n / a) / j ≤ C.uMax
    · rw [if_pos htMax]
      unfold W; rw [if_pos ⟨ht2, hdiv_eq ▸ htMax⟩, hdiv_eq, hgcd]
      have hfl : ((SINV / j : ℕ) : ℝ) ≤ (SINV : ℝ) / (j : ℝ) := by
        rw [le_div_iff₀ hjR]; exact_mod_cast Nat.div_mul_le_self SINV j
      have h1 := mul_le_mul_of_nonneg_left hfl
        (Nat.cast_nonneg (wInt C (bandOf ((2 * n / a) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD a)))))
      have h2 := div_le_div_of_nonneg_right h1
        (show (0 : ℝ) ≤ (C.den : ℝ) * (SINV : ℝ) * (a : ℝ) by norm_num [SINV]; positivity)
      have heq : (wInt C (bandOf ((2 * n / a) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD a))) : ℝ) *
          ((SINV : ℝ) / (j : ℝ)) / ((C.den : ℝ) * (SINV : ℝ) * (a : ℝ)) =
          (wInt C (bandOf ((2 * n / a) / j)) (gcdIdxP C.nD (j * divAt (gcdIdxP C.nD a))) : ℝ) /
            ((C.den : ℝ) * ((j * a : ℕ) : ℝ)) := by
        push_cast; field_simp [hjR.ne', haR.ne', hdenR.ne', (show (SINV : ℝ) ≠ 0 by norm_num [SINV])]
      linarith
    · rw [if_neg htMax]; simp only [Nat.cast_zero, zero_mul, zero_div]; exact W_nonneg C n (j * a)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_div] at hsum
  have hdiv := div_le_div_of_nonneg_right hcovR
    (show (0 : ℝ) ≤ (C.den : ℝ) * (SINV : ℝ) * (a : ℝ) by norm_num [SINV]; positivity)
  linarith

lemma dvd_gcd_pOf_iff {nD ki : ℕ} (hD : ValidND nD) (hki : ki < nD) (m : ℕ) :
    divAt ki ∣ divAt (gcdIdxP nD m) ↔ divAt ki ∣ m := by
  rw [divAt_gcdIdxP hD, Nat.dvd_gcd_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, divAt_dvd_pOf hD hki⟩⟩

lemma sum_cInt_div_lcm_eq {C : PCert} (hD : ValidND C.nD) {a bi : ℕ} (ha : 0 < a) :
    ∑ ki ∈ range C.nD, (cInt C bi ki : ℝ) / (Nat.lcm a (divAt ki) : ℝ) =
      (1 / ((a : ℝ) * (pOf C.nD : ℝ))) *
        ∑ di ∈ range C.nD, (multCntP C.nD a di : ℝ) * (wInt C bi di : ℝ) := by
  let P := pOf C.nD
  have hPpos : 0 < P := pOf_pos
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hPR : (0 : ℝ) < P := by exact_mod_cast hPpos
  have h1 : ∑ r ∈ range P, (wInt C bi (gcdIdxP C.nD (a * r)) : ℝ) =
      ∑ di ∈ range C.nD, (multCntP C.nD a di : ℝ) * (wInt C bi di : ℝ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := range P) (t := range C.nD) (g := fun r => gcdIdxP C.nD (a * r))
      (fun r _ => mem_range.mpr (gcdIdxP_lt hD (a * r)))
      (f := fun r => (wInt C bi (gcdIdxP C.nD (a * r)) : ℝ))
    rw [← hfib]; apply Finset.sum_congr rfl; intro di hdi; rw [mem_range] at hdi
    have hfilt : (range P).filter (fun r => gcdIdxP C.nD (a * r) = di) =
        (range P).filter (fun r => Nat.gcd (a * r) P = divAt di) := by
      ext r; simp only [mem_filter, mem_range, and_congr_right_iff]; intro _
      exact ⟨fun h => by rw [← h, divAt_gcdIdxP hD],
             fun h => divAt_inj (lt_of_lt_of_le (gcdIdxP_lt hD _) (nD_le_16 hD))
               (lt_of_lt_of_le hdi (nD_le_16 hD)) (by rw [divAt_gcdIdxP hD, h])⟩
    have hcongr : ∑ r ∈ (range P).filter (fun r => gcdIdxP C.nD (a * r) = di),
        (wInt C bi (gcdIdxP C.nD (a * r)) : ℝ) =
        ∑ _r ∈ (range P).filter (fun r => gcdIdxP C.nD (a * r) = di), (wInt C bi di : ℝ) :=
      Finset.sum_congr rfl (fun r hr => by rw [(mem_filter.mp hr).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfilt]; rfl
  have h2 : ∑ r ∈ range P, (wInt C bi (gcdIdxP C.nD (a * r)) : ℝ) =
      ∑ ki ∈ range C.nD, (cInt C bi ki : ℝ) * (((a : ℝ) * (P : ℝ)) / (Nat.lcm a (divAt ki) : ℝ)) := by
    calc ∑ r ∈ range P, (wInt C bi (gcdIdxP C.nD (a * r)) : ℝ)
        = ∑ r ∈ range P, ∑ ki ∈ range C.nD,
            if divAt ki ∣ divAt (gcdIdxP C.nD (a * r)) then (cInt C bi ki : ℝ) else 0 :=
          Finset.sum_congr rfl (fun r _ => wInt_eq_sum_cInt hD (gcdIdxP_lt hD (a * r)))
      _ = ∑ ki ∈ range C.nD, ∑ r ∈ range P,
            if divAt ki ∣ a * r then (cInt C bi ki : ℝ) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ki hki
          apply Finset.sum_congr rfl; intro r _
          simp only [dvd_gcd_pOf_iff hD (mem_range.mp hki)]
      _ = ∑ ki ∈ range C.nD, (cInt C bi ki : ℝ) * (((range P).filter (fun r => divAt ki ∣ a * r)).card : ℝ) := by
          apply Finset.sum_congr rfl; intro ki _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ ki ∈ range C.nD, (cInt C bi ki : ℝ) * (((a : ℝ) * (P : ℝ)) / (Nat.lcm a (divAt ki) : ℝ)) := by
          apply Finset.sum_congr rfl; intro ki hki
          rw [card_dvd_mul_range ha divAt_pos (divAt_dvd_pOf hD (mem_range.mp hki))]
  rw [← h1, h2, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ki _; dsimp only [P] at *; field_simp [haR.ne', hPR.ne']

lemma sum_W_div_eq {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax)
    {n a bLim : ℕ} (ha : 1 ≤ a) (hbLim : bLim ≤ nBOf C.uMax) :
    ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m ∧ 2 * n / m ≤ C.uMax ∧ bandOf (2 * n / m) < bLim),
      W C n m =
    (1 / (C.den : ℝ)) *
      ∑ ki ∈ range C.nD, (1 / (Nat.lcm a (divAt ki) : ℝ)) *
        ∑ bi ∈ range bLim,
          ((cTr C bLim bi ki - cTr C bLim (bi + 1) ki : ℤ) : ℝ) *
            ∑ j ∈ Ioc (2 * n / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1))) (n / Nat.lcm a (divAt ki)),
              (1 : ℝ) / (j : ℝ) := by
  let S := (Icc 1 n).filter (fun m => a ∣ m ∧ 2 * n / m ≤ C.uMax ∧ bandOf (2 * n / m) < bLim)
  have hpart : ∑ m ∈ S, W C n m =
      ∑ bi ∈ range bLim, ∑ m ∈ S.filter (fun m => bandOf (2 * n / m) = bi), W C n m :=
    (Finset.sum_fiberwise_of_maps_to (fun m hm => mem_range.mpr (mem_filter.mp hm).2.2.2) (f := W C n)).symm
  rw [hpart]
  have hband : ∀ bi ∈ range bLim,
      ∑ m ∈ S.filter (fun m => bandOf (2 * n / m) = bi), W C n m =
      (1 / (C.den : ℝ)) * ∑ ki ∈ range C.nD,
        ((cInt C bi ki : ℝ) / (Nat.lcm a (divAt ki) : ℝ)) *
          ∑ j ∈ Ioc (2 * n / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1)))
                    (2 * n / (Nat.lcm a (divAt ki) * loOf bi)), (1 : ℝ) / (j : ℝ) := by
    intro bi hbi_mem
    have hbi_lim : bi < bLim := mem_range.mp hbi_mem
    let Sbi := S.filter (fun m => bandOf (2 * n / m) = bi)
    have hexp : ∑ m ∈ Sbi, W C n m =
        ∑ m ∈ Sbi, (1 / (C.den : ℝ)) * ∑ ki ∈ range C.nD,
          if divAt ki ∣ m then (cInt C bi ki : ℝ) / (m : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro m hm
      have hmS := (mem_filter.mp hm).1; have hmb := (mem_filter.mp hm).2
      have hmIcc := mem_Icc.mp (mem_filter.mp hmS).1; have hmMax := (mem_filter.mp hmS).2.2.1
      have ht2 : 2 ≤ 2 * n / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      unfold W; rw [if_pos ⟨ht2, hmMax⟩, hmb, wInt_eq_sum_cInt hD (gcdIdxP_lt hD m)]
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ki hki
      simp only [dvd_gcd_pOf_iff hD (mem_range.mp hki)]
      split_ifs <;> ring
    rw [hexp, ← Finset.mul_sum, Finset.sum_comm]; congr 1
    apply Finset.sum_congr rfl; intro ki _
    let k := divAt ki
    let L := Nat.lcm a k
    have hL_pos : 0 < L := Nat.lcm_pos (by omega) divAt_pos
    rw [← Finset.sum_filter]
    have himg : Sbi.filter (fun m => k ∣ m) =
        (Ioc (2 * n / (L * (hiOf C.uMax bi + 1))) (2 * n / (L * loOf bi))).image (fun j => j * L) := by
      ext m; simp only [Sbi, S, mem_filter, mem_Icc, mem_image, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨⟨hm1, hmn⟩, hadvd, hmMax, _⟩, hmb⟩, hkdvd⟩
        obtain ⟨j, rfl⟩ := Nat.lcm_dvd hadvd hkdvd
        have hL_eq : Nat.lcm a k = L := rfl
        rw [hL_eq] at hm1 hmn hmMax hmb
        refine ⟨j, ⟨?_, ?_⟩, Nat.mul_comm j L⟩
        · have ht2 : 2 ≤ 2 * n / (L * j) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hhi := ((bandOf_eq_iff ht2 hmMax).mp hmb).2
          have hlt : 2 * n < (hiOf C.uMax bi + 1) * (L * j) :=
            Nat.lt_mul_of_div_lt (show 2 * n / (L * j) < hiOf C.uMax bi + 1 by omega) (by omega : 0 < L * j)
          exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hL_pos (by omega))).mpr (by nlinarith)
        · have ht2 : 2 ≤ 2 * n / (L * j) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hlo := ((bandOf_eq_iff ht2 hmMax).mp hmb).1
          have hmul : loOf bi * (L * j) ≤ 2 * n := (Nat.le_div_iff_mul_le (by omega)).mp hlo
          exact (Nat.le_div_iff_mul_le (Nat.mul_pos hL_pos (by have := loOf_ge_two bi; omega))).mpr (by nlinarith)
      · rintro ⟨j, ⟨hj_lo, hj_hi⟩, rfl⟩
        have hj_pos : 0 < j := Nat.zero_lt_of_lt hj_lo
        have hmul_hi : j * (L * loOf bi) ≤ 2 * n :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos hL_pos (by have := loOf_ge_two bi; omega))).mp hj_hi
        have hmul_lo : 2 * n < j * (L * (hiOf C.uMax bi + 1)) :=
          (Nat.div_lt_iff_lt_mul (Nat.mul_pos hL_pos (by omega))).mp hj_lo
        have hlo2 : 2 ≤ loOf bi := loOf_ge_two bi
        have hjn : j * L ≤ n := by nlinarith
        have ht2 : 2 ≤ 2 * n / (j * L) := (Nat.le_div_iff_mul_le (Nat.mul_pos hj_pos hL_pos)).mpr (by nlinarith)
        have hlo_le : loOf bi ≤ 2 * n / (j * L) := (Nat.le_div_iff_mul_le (Nat.mul_pos hj_pos hL_pos)).mpr (by nlinarith)
        have hle_hi : 2 * n / (j * L) ≤ hiOf C.uMax bi := by
          have hlt : 2 * n / (j * L) < hiOf C.uMax bi + 1 :=
            (Nat.div_lt_iff_lt_mul (Nat.mul_pos hj_pos hL_pos)).mpr (by nlinarith)
          omega
        have htMax : 2 * n / (j * L) ≤ C.uMax := le_trans hle_hi (hiOf_le_uMax C.uMax bi)
        have hband_eq : bandOf (2 * n / (j * L)) = bi := (bandOf_eq_iff ht2 htMax).mpr ⟨hlo_le, hle_hi⟩
        refine ⟨⟨⟨⟨Nat.mul_pos hj_pos hL_pos, hjn⟩,
          dvd_trans (Nat.dvd_lcm_left a k) (dvd_mul_left L j), htMax, hband_eq ▸ hbi_lim⟩, hband_eq⟩,
          dvd_trans (Nat.dvd_lcm_right a k) (dvd_mul_left L j)⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hL_pos h), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; push_cast; ring
  rw [Finset.sum_congr rfl hband, ← Finset.mul_sum, Finset.sum_comm]; congr 1
  apply Finset.sum_congr rfl; intro ki _
  let L := Nat.lcm a (divAt ki)
  have hpull : ∑ bi ∈ range bLim,
      ((cInt C bi ki : ℝ) / (L : ℝ)) *
        ∑ j ∈ Ioc (2 * n / (L * (hiOf C.uMax bi + 1))) (2 * n / (L * loOf bi)), (1 : ℝ) / (j : ℝ) =
      (1 / (L : ℝ)) * ∑ bi ∈ range bLim,
        (cInt C bi ki : ℝ) *
          ∑ j ∈ Ioc (2 * n / (L * (hiOf C.uMax bi + 1))) (2 * n / (L * loOf bi)), (1 : ℝ) / (j : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bi _; ring
  rw [hpull]; congr 1
  let g : ℕ → ℝ := fun bi => ∑ j ∈ Ioc (2 * n / (L * (hiOf C.uMax bi + 1))) (n / L), (1 : ℝ) / (j : ℝ)
  have hband_diff : ∀ bi < bLim,
      ∑ j ∈ Ioc (2 * n / (L * (hiOf C.uMax bi + 1))) (2 * n / (L * loOf bi)), (1 : ℝ) / (j : ℝ) =
      g bi - (if bi = 0 then 0 else g (bi - 1)) := by
    intro bi hbi
    have hL_pos : 0 < L := Nat.lcm_pos (by omega) divAt_pos
    have hbi_nB : bi < nBOf C.uMax := lt_of_lt_of_le hbi hbLim
    have hlo_le_hi : loOf bi ≤ hiOf C.uMax bi + 1 := by have := loOf_le_hiOf hu hbi_nB; omega
    have hle1 : 2 * n / (L * (hiOf C.uMax bi + 1)) ≤ 2 * n / (L * loOf bi) :=
      Nat.div_le_div_left (Nat.mul_le_mul_left L hlo_le_hi) (Nat.mul_pos hL_pos (by have := loOf_ge_two bi; omega))
    have hle2 : 2 * n / (L * loOf bi) ≤ n / L := by
      have h1 : 2 * n / (L * 2) = n / L := by rw [Nat.mul_comm L 2, Nat.mul_div_mul_left n L (by omega)]
      rw [← h1]; exact Nat.div_le_div_left (Nat.mul_le_mul_left L (loOf_ge_two bi)) (Nat.mul_pos hL_pos (by omega))
    have hadd := Finset.sum_Ioc_consecutive (fun j : ℕ => (1 : ℝ) / (j : ℝ)) hle1 hle2
    cases bi with
    | zero =>
      simp only [↓reduceIte, sub_zero]
      have hlo0 : loOf 0 = 2 := rfl
      have h2eq : 2 * n / (L * 2) = n / L := by rw [Nat.mul_comm L 2, Nat.mul_div_mul_left n L (by omega)]
      dsimp only [g]; rw [hlo0, h2eq]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hlo_succ : loOf (m + 1) = hiOf C.uMax m + 1 := loOf_succ_eq_hiOf_succ hu hbi_nB
      dsimp only [g]; rw [hlo_succ] at hadd ⊢; linarith
  have habel : ∀ K : ℕ,
      ∑ bi ∈ range K, (cInt C bi ki : ℝ) * (g bi - (if bi = 0 then 0 else g (bi - 1))) =
      ∑ bi ∈ range K, ((cInt C bi ki : ℝ) - (if bi + 1 < K then (cInt C (bi + 1) ki : ℝ) else 0)) * g bi := by
    intro K; induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, lt_self_iff_false, sub_zero]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hcongr : ∑ x ∈ range m',
            ((cInt C x ki : ℝ) - (if x + 1 < m' + 1 then (cInt C (x + 1) ki : ℝ) else 0)) * g x =
            ∑ x ∈ range m',
            ((cInt C x ki : ℝ) - (if x + 1 < m' + 1 + 1 then (cInt C (x + 1) ki : ℝ) else 0)) * g x := by
          apply Finset.sum_congr rfl; intro x hx; rw [mem_range] at hx; rw [if_pos (by omega), if_pos (by omega)]
        rw [hcongr, if_neg (by omega : ¬ m' + 1 < m' + 1), if_pos (by omega : m' + 1 < m' + 1 + 1)]; ring
  calc ∑ bi ∈ range bLim, (cInt C bi ki : ℝ) *
        ∑ j ∈ Ioc (2 * n / (L * (hiOf C.uMax bi + 1))) (2 * n / (L * loOf bi)), (1 : ℝ) / (j : ℝ)
      = ∑ bi ∈ range bLim, (cInt C bi ki : ℝ) * (g bi - (if bi = 0 then 0 else g (bi - 1))) :=
        Finset.sum_congr rfl (fun bi hbi => by rw [hband_diff bi (mem_range.mp hbi)])
    _ = ∑ bi ∈ range bLim, ((cInt C bi ki : ℝ) - (if bi + 1 < bLim then (cInt C (bi + 1) ki : ℝ) else 0)) * g bi :=
        habel bLim
    _ = ∑ bi ∈ range bLim, ((cTr C bLim bi ki - cTr C bLim (bi + 1) ki : ℤ) : ℝ) * g bi := by
        apply Finset.sum_congr rfl; intro bi hbi; dsimp only [cTr]; rw [if_pos (mem_range.mp hbi)]
        split_ifs <;> push_cast <;> ring

lemma sum_dc_log_eq {C : PCert} (hu : 2 ≤ C.uMax) {bLim ki : ℕ} (hbLim : bLim ≤ nBOf C.uMax) :
    ∑ bi ∈ range bLim,
      ((cTr C bLim bi ki - cTr C bLim (bi + 1) ki : ℤ) : ℝ) *
        Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2) =
    ∑ bi ∈ range bLim,
      (cInt C bi ki : ℝ) * Real.log (((hiOf C.uMax bi : ℝ) + 1) / (loOf bi : ℝ)) := by
  let Lf : ℕ → ℝ := fun bi => Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)
  have hlog_step : ∀ bi < bLim,
      Real.log (((hiOf C.uMax bi : ℝ) + 1) / (loOf bi : ℝ)) =
      Lf bi - (if bi = 0 then 0 else Lf (bi - 1)) := by
    intro bi hbi
    have hbi_nB : bi < nBOf C.uMax := lt_of_lt_of_le hbi hbLim
    have hhi_pos : (0 : ℝ) < (hiOf C.uMax bi : ℝ) + 1 := by positivity
    cases bi with
    | zero => simp only [↓reduceIte, sub_zero, Lf]; have hlo0 : loOf 0 = 2 := rfl; rw [hlo0]; norm_num
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Lf]
      have hlo_succ : loOf (m + 1) = hiOf C.uMax m + 1 := loOf_succ_eq_hiOf_succ hu hbi_nB
      have hm_pos : (0 : ℝ) < (hiOf C.uMax m : ℝ) + 1 := by positivity
      rw [hlo_succ]; push_cast
      rw [Real.log_div hhi_pos.ne' hm_pos.ne', Real.log_div hhi_pos.ne' two_ne_zero,
        Real.log_div hm_pos.ne' two_ne_zero]; ring
  have habel : ∀ K : ℕ,
      ∑ bi ∈ range K, (cInt C bi ki : ℝ) * (Lf bi - (if bi = 0 then 0 else Lf (bi - 1))) =
      ∑ bi ∈ range K, ((cInt C bi ki : ℝ) - (if bi + 1 < K then (cInt C (bi + 1) ki : ℝ) else 0)) * Lf bi := by
    intro K; induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, lt_self_iff_false, sub_zero]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hcongr : ∑ x ∈ range m',
            ((cInt C x ki : ℝ) - (if x + 1 < m' + 1 then (cInt C (x + 1) ki : ℝ) else 0)) * Lf x =
            ∑ x ∈ range m',
            ((cInt C x ki : ℝ) - (if x + 1 < m' + 1 + 1 then (cInt C (x + 1) ki : ℝ) else 0)) * Lf x := by
          apply Finset.sum_congr rfl; intro x hx; rw [mem_range] at hx; rw [if_pos (by omega), if_pos (by omega)]
        rw [hcongr, if_neg (by omega : ¬ m' + 1 < m' + 1), if_pos (by omega : m' + 1 < m' + 1 + 1)]; ring
  symm
  calc ∑ bi ∈ range bLim, (cInt C bi ki : ℝ) * Real.log (((hiOf C.uMax bi : ℝ) + 1) / (loOf bi : ℝ))
      = ∑ bi ∈ range bLim, (cInt C bi ki : ℝ) * (Lf bi - (if bi = 0 then 0 else Lf (bi - 1))) :=
        Finset.sum_congr rfl (fun bi hbi => by rw [hlog_step bi (mem_range.mp hbi)])
    _ = ∑ bi ∈ range bLim, ((cInt C bi ki : ℝ) - (if bi + 1 < bLim then (cInt C (bi + 1) ki : ℝ) else 0)) * Lf bi :=
        habel bLim
    _ = ∑ bi ∈ range bLim, ((cTr C bLim bi ki - cTr C bLim (bi + 1) ki : ℤ) : ℝ) * Lf bi := by
        apply Finset.sum_congr rfl; intro bi hbi; dsimp only [cTr]; rw [if_pos (mem_range.mp hbi)]
        split_ifs <;> push_cast <;> ring

lemma sum_dc_eq_c0 (C : PCert) {bLim ki : ℕ} (hb : 0 < bLim) :
    ∑ bi ∈ range bLim, ((cTr C bLim bi ki - cTr C bLim (bi + 1) ki : ℤ) : ℝ) = (cInt C 0 ki : ℝ) := by
  have htele : ∀ K : ℕ, ∑ bi ∈ range K, ((cTr C bLim bi ki : ℝ) - (cTr C bLim (bi + 1) ki : ℝ)) =
      (cTr C bLim 0 ki : ℝ) - (cTr C bLim K ki : ℝ) := by
    intro K; induction K with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hcast : ∑ bi ∈ range bLim, ((cTr C bLim bi ki - cTr C bLim (bi + 1) ki : ℤ) : ℝ) =
      ∑ bi ∈ range bLim, ((cTr C bLim bi ki : ℝ) - (cTr C bLim (bi + 1) ki : ℝ)) :=
    Finset.sum_congr rfl (fun bi _ => by push_cast; ring)
  rw [hcast, htele]; dsimp only [cTr]; rw [if_pos hb, if_neg (by omega)]; simp


-- ============================================================================
-- Section 5: Symbolic & concrete residual bounds + Engine 2 (`a ∤ m`)
-- ============================================================================

lemma sym_top_abs_le {n nMin L : ℕ} (hn : nMin ≤ n) (hL : 0 < L) (hden : L < 2 * nMin) :
    |Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))| ≤
      (L : ℝ) / (2 * (nMin : ℝ) - (L : ℝ)) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hnR : (nMin : ℝ) ≤ n := by exact_mod_cast hn
  have hdenR : (0 : ℝ) < 2 * (nMin : ℝ) - (L : ℝ) := by
    have : (L : ℝ) < 2 * (nMin : ℝ) := by exact_mod_cast hden
    linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hX_pos : (0 : ℝ) < (n : ℝ) / (L : ℝ) := by positivity
  let B := n / L
  have hB_le : (B : ℝ) ≤ (n : ℝ) / (L : ℝ) := by
    dsimp only [B]; rw [le_div_iff₀ hLR]; exact_mod_cast Nat.div_mul_le_self n L
  have hX_lt_B1 : (n : ℝ) / (L : ℝ) - 1 < (B : ℝ) := by
    have hnat : n < (B + 1) * L := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hL
    have hnatR : (n : ℝ) < ((B : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hnat
    have : (n : ℝ) / (L : ℝ) < (B : ℝ) + 1 := (div_lt_iff₀ hLR).mpr (by linarith)
    linarith
  rw [abs_le]; constructor
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) / (L : ℝ)) / ((B : ℝ) + 1 / 2) by positivity)
    rw [Real.log_div hX_pos.ne' (by positivity)] at h1
    have hBhalf_pos : (0 : ℝ) < (n : ℝ) / (L : ℝ) - 1 / 2 := by
      have h2n : (L : ℝ) < 2 * (n : ℝ) := by linarith
      rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hLR]; linarith
    have h2 : ((n : ℝ) / (L : ℝ)) / ((B : ℝ) + 1 / 2) ≤ ((n : ℝ) / (L : ℝ)) / ((n : ℝ) / (L : ℝ) - 1 / 2) :=
      div_le_div_of_nonneg_left hX_pos.le hBhalf_pos (by linarith)
    have h3 : ((n : ℝ) / (L : ℝ)) / ((n : ℝ) / (L : ℝ) - 1 / 2) - 1 = (L : ℝ) / (2 * (n : ℝ) - (L : ℝ)) := by
      have hne1 : (n : ℝ) / (L : ℝ) - 1 / 2 ≠ 0 := hBhalf_pos.ne'
      have hne2 : 2 * (n : ℝ) - (L : ℝ) ≠ 0 := by linarith
      have hne2' : (n : ℝ) * 2 - (L : ℝ) ≠ 0 := by linarith
      field_simp [hLR.ne', hne1, hne2, hne2']; ring
    have h4 : (L : ℝ) / (2 * (n : ℝ) - (L : ℝ)) ≤ (L : ℝ) / (2 * (nMin : ℝ) - (L : ℝ)) :=
      div_le_div_of_nonneg_left hLR.le hdenR (by linarith)
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((B : ℝ) + 1 / 2) / ((n : ℝ) / (L : ℝ)) by positivity)
    rw [Real.log_div (by positivity) hX_pos.ne'] at h1
    have h2 : ((B : ℝ) + 1 / 2) / ((n : ℝ) / (L : ℝ)) ≤ ((n : ℝ) / (L : ℝ) + 1 / 2) / ((n : ℝ) / (L : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) hX_pos.le
    have h3 : ((n : ℝ) / (L : ℝ) + 1 / 2) / ((n : ℝ) / (L : ℝ)) - 1 = (L : ℝ) / (2 * (n : ℝ)) := by
      field_simp [hLR.ne', hn_pos.ne']; ring
    have h4 : (L : ℝ) / (2 * (n : ℝ)) ≤ (L : ℝ) / (2 * (nMin : ℝ) - (L : ℝ)) :=
      div_le_div_of_nonneg_left hLR.le hdenR (by linarith)
    linarith

lemma sym_R_bounds {n nMin L h1 : ℕ} (hn : nMin ≤ n) (hL : 0 < L) (hh1 : 2 ≤ h1)
    (ham : 1 ≤ 2 * nMin / (L * h1)) :
    -((L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ)) + 1 / (24 * ((2 * nMin / (L * h1) : ℕ) : ℝ) ^ 2)) ≤
      (∑ j ∈ Ioc (2 * n / (L * h1)) (n / L), (1 : ℝ) / (j : ℝ)) -
        (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))) -
        Real.log ((h1 : ℝ) / 2) ∧
    (∑ j ∈ Ioc (2 * n / (L * h1)) (n / L), (1 : ℝ) / (j : ℝ)) -
        (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))) -
        Real.log ((h1 : ℝ) / 2) ≤
      (L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ)) := by
  let A := 2 * n / (L * h1)
  let B := n / L
  let am := 2 * nMin / (L * h1)
  have hLh1_pos : 0 < L * h1 := Nat.mul_pos hL (by omega)
  have hLh1_le : L * h1 ≤ 2 * nMin := by have := (Nat.le_div_iff_mul_le hLh1_pos).mp ham; omega
  have hA_ge_am : am ≤ A := Nat.div_le_div_right (by omega)
  have hA_ge1 : 1 ≤ A := le_trans ham hA_ge_am
  have hAB : A ≤ B := by
    dsimp only [A, B]
    have h1' : 2 * n / (L * 2) = n / L := by rw [Nat.mul_comm L 2, Nat.mul_div_mul_left n L (by omega)]
    rw [← h1']; exact Nat.div_le_div_left (Nat.mul_le_mul_left L hh1) (Nat.mul_pos hL (by omega))
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hh1R : (0 : ℝ) < h1 := by exact_mod_cast (by omega : 0 < h1)
  have hnR : (nMin : ℝ) ≤ n := by exact_mod_cast hn
  have hLh1R : (L : ℝ) * (h1 : ℝ) ≤ 2 * (nMin : ℝ) := by exact_mod_cast hLh1_le
  have hLh1R_pos : (0 : ℝ) < (L : ℝ) * (h1 : ℝ) := mul_pos hLR hh1R
  have hden_pos : (0 : ℝ) < 4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ) := by linarith
  have hnMin_pos : (0 : ℝ) < nMin := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  let X : ℝ := 2 * (n : ℝ) / ((L : ℝ) * (h1 : ℝ))
  have hX_pos : (0 : ℝ) < X := by positivity
  have hA_le_X : (A : ℝ) ≤ X := by
    dsimp only [A, X]; rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (2 * n) (L * h1)
  have hX_lt_A1 : X - 1 < (A : ℝ) := by
    have hnat : 2 * n < (A + 1) * (L * h1) := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hLh1_pos
    have hnatR : (2 : ℝ) * n < ((A : ℝ) + 1) * ((L : ℝ) * (h1 : ℝ)) := by exact_mod_cast hnat
    have : X < (A : ℝ) + 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hX_ge1 : (1 : ℝ) ≤ X := le_trans (by exact_mod_cast hA_ge1) hA_le_X
  have hlog_split : Real.log ((n : ℝ) / (L : ℝ)) - Real.log ((A : ℝ) + 1 / 2) - Real.log ((h1 : ℝ) / 2) =
      Real.log (X / ((A : ℝ) + 1 / 2)) := by
    have hratio : ((n : ℝ) / (L : ℝ)) / ((h1 : ℝ) / 2) = X := by dsimp only [X]; field_simp
    have hlogX : Real.log X = Real.log ((n : ℝ) / (L : ℝ)) - Real.log ((h1 : ℝ) / 2) := by
      rw [← hratio, Real.log_div (by positivity) (by positivity)]
    rw [Real.log_div hX_pos.ne' (by positivity), hlogX]; ring
  have hlogX_ub : Real.log (X / ((A : ℝ) + 1 / 2)) ≤
      (L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ)) := by
    have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < X / ((A : ℝ) + 1 / 2) by positivity)
    have h2' : X / ((A : ℝ) + 1 / 2) ≤ X / (X - 1 / 2) :=
      div_le_div_of_nonneg_left hX_pos.le (by linarith) (by linarith)
    have h3' : X / (X - 1 / 2) - 1 = (L : ℝ) * (h1 : ℝ) / (4 * (n : ℝ) - (L : ℝ) * (h1 : ℝ)) := by
      have hne1 : X - 1 / 2 ≠ 0 := by linarith
      have hne2 : 4 * (n : ℝ) - (L : ℝ) * (h1 : ℝ) ≠ 0 := by linarith
      have hstep1 : X / (X - 1 / 2) - 1 = (1 / 2) / (X - 1 / 2) := by
        rw [div_sub_one hne1]; ring
      rw [hstep1, div_eq_div_iff hne1 hne2]
      dsimp only [X]; field_simp [hLR.ne', hh1R.ne']; ring
    have h4' : (L : ℝ) * (h1 : ℝ) / (4 * (n : ℝ) - (L : ℝ) * (h1 : ℝ)) ≤
        (L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
    linarith
  have hlogX_lb : -((L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ))) ≤ Real.log (X / ((A : ℝ) + 1 / 2)) := by
    have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((A : ℝ) + 1 / 2) / X by positivity)
    have hneg : Real.log (((A : ℝ) + 1 / 2) / X) = -Real.log (X / ((A : ℝ) + 1 / 2)) := by
      rw [Real.log_div (by positivity) hX_pos.ne', Real.log_div hX_pos.ne' (by positivity)]; ring
    have h2' : ((A : ℝ) + 1 / 2) / X ≤ (X + 1 / 2) / X :=
      div_le_div_of_nonneg_right (by linarith) hX_pos.le
    have h3' : (X + 1 / 2) / X - 1 = (L : ℝ) * (h1 : ℝ) / (4 * (n : ℝ)) := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      dsimp only [X]; field_simp [hLR.ne', hh1R.ne', hn0]; ring
    have h4' : (L : ℝ) * (h1 : ℝ) / (4 * (n : ℝ)) ≤ (L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  constructor
  · have hH := log_mid_sub_H_le hA_ge1 hAB
    have ham_sq : 1 / (24 * (A : ℝ) ^ 2) ≤ 1 / (24 * (am : ℝ) ^ 2) := by
      have hamR : (1 : ℝ) ≤ am := by exact_mod_cast ham
      apply one_div_le_one_div_of_le (by positivity)
      have hAam : (am : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge_am
      nlinarith
    linarith
  · have hH := H_le_log_mid hA_ge1 hAB
    linarith

def symTopErr (P nMin L : ℕ) (c0 : ℤ) : ℕ :=
  if c0 == 0 then 0 else ceilDiv (c0.natAbs * P * STOT) (2 * nMin - L)

def symStepErrPos (P nMin L h1 : ℕ) (dc : ℤ) : ℕ :=
  if dc == 0 then 0
  else if 0 < dc then ceilDiv (dc.toNat * h1 * P * STOT) (4 * nMin - L * h1)
  else
    let dm := (-dc).toNat
    let am := 2 * nMin / (L * h1)
    ceilDiv (dm * h1 * P * STOT) (4 * nMin) + ceilDiv (dm * P * STOT) (24 * L * am * am)

def symStepErrNeg (P nMin L h1 : ℕ) (dc : ℤ) : ℕ :=
  symStepErrPos P nMin L h1 (-dc)

lemma symTopErr_sound {P n nMin L : ℕ} {c0 : ℤ}
    (hP : 0 < P) (hn : nMin ≤ n) (hL : 0 < L) (hden : L < 2 * nMin) :
    |(c0 : ℝ) / (L : ℝ) * (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ)))| ≤
      (symTopErr P nMin L c0 : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
  by_cases hc0 : c0 = 0
  · subst hc0; simp [symTopErr]
  · have hne : (c0 == 0) = false := by simp [hc0]
    unfold symTopErr; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hPR : (0 : ℝ) < P := by exact_mod_cast hP
    have hlog := sym_top_abs_le hn hL hden
    rw [abs_mul, abs_div, abs_of_pos hLR]
    have h1 := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ |(c0 : ℝ)| / (L : ℝ) by positivity)
    have habs : |(c0 : ℝ)| = (c0.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hcancel : |(c0 : ℝ)| / (L : ℝ) * ((L : ℝ) / (2 * (nMin : ℝ) - (L : ℝ))) =
        (c0.natAbs : ℝ) / (2 * (nMin : ℝ) - (L : ℝ)) := by rw [habs]; field_simp [hLR.ne']
    have hceil := div_le_ceilDiv (p := c0.natAbs * P * STOT) (q := 2 * nMin - L) (by omega)
    have hq_cast : ((2 * nMin - L : ℕ) : ℝ) = 2 * (nMin : ℝ) - (L : ℝ) := by
      rw [Nat.cast_sub (by omega : L ≤ 2 * nMin)]; push_cast; ring
    have h2 : (c0.natAbs : ℝ) / (2 * (nMin : ℝ) - (L : ℝ)) ≤
        (ceilDiv (c0.natAbs * P * STOT) (2 * nMin - L) : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
      rw [le_div_iff₀ (by norm_num [STOT]; positivity)]
      have : (c0.natAbs : ℝ) / (2 * (nMin : ℝ) - (L : ℝ)) * ((P : ℝ) * (STOT : ℝ)) =
          ((c0.natAbs * P * STOT : ℕ) : ℝ) / ((2 * nMin - L : ℕ) : ℝ) := by rw [hq_cast]; push_cast; ring
      rw [this]; exact hceil
    linarith

lemma symStepErrPos_sound {P n nMin L h1 : ℕ} {dc : ℤ}
    (hP : 0 < P) (hn : nMin ≤ n) (hL : 0 < L) (hh1 : 2 ≤ h1)
    (ham : dc ≠ 0 → 1 ≤ 2 * nMin / (L * h1)) :
    ((dc : ℝ) / (L : ℝ)) *
      ((∑ j ∈ Ioc (2 * n / (L * h1)) (n / L), (1 : ℝ) / (j : ℝ)) -
        (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))) -
        Real.log ((h1 : ℝ) / 2)) ≤
      (symStepErrPos P nMin L h1 dc : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
  by_cases hdc : dc = 0
  · subst hdc; simp [symStepErrPos]
  · have hne : (dc == 0) = false := by simp [hdc]
    have ham1 := ham hdc
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hPR : (0 : ℝ) < P := by exact_mod_cast hP
    have hR := sym_R_bounds hn hL hh1 ham1
    have hLh1_pos : 0 < L * h1 := Nat.mul_pos hL (by omega)
    have hLh1_le : L * h1 ≤ 2 * nMin := by
      have := (Nat.le_div_iff_mul_le hLh1_pos).mp ham1; omega
    let am := 2 * nMin / (L * h1)
    unfold symStepErrPos; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne hdc with hlt | hgt
    · rw [if_neg (by omega : ¬ 0 < dc)]
      let dm := (-dc).toNat
      have hdc_eq : (dc : ℝ) = -(dm : ℝ) := by
        have hZ : dc = -(dm : ℤ) := by dsimp only [dm]; omega
        exact_mod_cast hZ
      rw [hdc_eq]
      have hmul := mul_le_mul_of_nonneg_left (show -((∑ j ∈ Ioc (2 * n / (L * h1)) (n / L), (1 : ℝ) / (j : ℝ)) -
            (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))) - Real.log ((h1 : ℝ) / 2)) ≤
            (L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ)) + 1 / (24 * (am : ℝ) ^ 2) by linarith [hR.1])
        (show (0 : ℝ) ≤ (dm : ℝ) / (L : ℝ) by positivity)
      have hcancel : (dm : ℝ) / (L : ℝ) * ((L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ)) + 1 / (24 * (am : ℝ) ^ 2)) =
          (dm : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ)) + (dm : ℝ) / (24 * (L : ℝ) * (am : ℝ) ^ 2) := by
        field_simp [hLR.ne']
      have hceil1 := div_le_ceilDiv (p := dm * h1 * P * STOT) (q := 4 * nMin) (by omega)
      have hceil2 := div_le_ceilDiv (p := dm * P * STOT) (q := 24 * L * am * am) (by positivity)
      have hb1 : (dm : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ)) ≤
          (ceilDiv (dm * h1 * P * STOT) (4 * nMin) : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
        rw [le_div_iff₀ (by norm_num [STOT]; positivity)]
        have : (dm : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ)) * ((P : ℝ) * (STOT : ℝ)) =
            ((dm * h1 * P * STOT : ℕ) : ℝ) / ((4 * nMin : ℕ) : ℝ) := by push_cast; ring
        rw [this]; exact hceil1
      have hb2 : (dm : ℝ) / (24 * (L : ℝ) * (am : ℝ) ^ 2) ≤
          (ceilDiv (dm * P * STOT) (24 * L * am * am) : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
        rw [le_div_iff₀ (by norm_num [STOT]; positivity)]
        have : (dm : ℝ) / (24 * (L : ℝ) * (am : ℝ) ^ 2) * ((P : ℝ) * (STOT : ℝ)) =
            ((dm * P * STOT : ℕ) : ℝ) / ((24 * L * am * am : ℕ) : ℝ) := by push_cast; ring
        rw [this]; exact hceil2
      have hrew : -(dm : ℝ) / (L : ℝ) *
          ((∑ j ∈ Ioc (2 * n / (L * h1)) (n / L), (1 : ℝ) / (j : ℝ)) -
            (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))) -
            Real.log ((h1 : ℝ) / 2)) =
          (dm : ℝ) / (L : ℝ) *
          (-((∑ j ∈ Ioc (2 * n / (L * h1)) (n / L), (1 : ℝ) / (j : ℝ)) -
            (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))) -
            Real.log ((h1 : ℝ) / 2))) := by ring
      rw [Nat.cast_add, add_div]
      change -(dm : ℝ) / (L : ℝ) * _ ≤
        (ceilDiv (dm * h1 * P * STOT) (4 * nMin) : ℝ) / ((P : ℝ) * (STOT : ℝ)) +
        (ceilDiv (dm * P * STOT) (24 * L * am * am) : ℝ) / ((P : ℝ) * (STOT : ℝ))
      linarith
    · rw [if_pos hgt]
      let dp := dc.toNat
      have hdc_eq : (dc : ℝ) = (dp : ℝ) := by
        have hZ : dc = (dp : ℤ) := by dsimp only [dp]; omega
        exact_mod_cast hZ
      rw [hdc_eq]
      have hmul := mul_le_mul_of_nonneg_left hR.2 (show (0 : ℝ) ≤ (dp : ℝ) / (L : ℝ) by positivity)
      have hcancel : (dp : ℝ) / (L : ℝ) * ((L : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ))) =
          (dp : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ)) := by field_simp [hLR.ne']
      have hceil := div_le_ceilDiv (p := dp * h1 * P * STOT) (q := 4 * nMin - L * h1) (by omega)
      have hq_cast : ((4 * nMin - L * h1 : ℕ) : ℝ) = 4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ) := by
        rw [Nat.cast_sub (by omega : L * h1 ≤ 4 * nMin)]; push_cast; ring
      have hb : (dp : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ)) ≤
          (ceilDiv (dp * h1 * P * STOT) (4 * nMin - L * h1) : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
        rw [le_div_iff₀ (by norm_num [STOT]; positivity)]
        have : (dp : ℝ) * (h1 : ℝ) / (4 * (nMin : ℝ) - (L : ℝ) * (h1 : ℝ)) * ((P : ℝ) * (STOT : ℝ)) =
            ((dp * h1 * P * STOT : ℕ) : ℝ) / ((4 * nMin - L * h1 : ℕ) : ℝ) := by rw [hq_cast]; push_cast; ring
        rw [this]; exact hceil
      linarith

lemma symStepErrNeg_sound {P n nMin L h1 : ℕ} {dc : ℤ}
    (hP : 0 < P) (hn : nMin ≤ n) (hL : 0 < L) (hh1 : 2 ≤ h1)
    (ham : dc ≠ 0 → 1 ≤ 2 * nMin / (L * h1)) :
    -(((dc : ℝ) / (L : ℝ)) *
      ((∑ j ∈ Ioc (2 * n / (L * h1)) (n / L), (1 : ℝ) / (j : ℝ)) -
        (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))) -
        Real.log ((h1 : ℝ) / 2))) ≤
      (symStepErrNeg P nMin L h1 dc : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
  have h := symStepErrPos_sound (dc := -dc) hP hn hL hh1 (fun hne => ham (by omega))
  unfold symStepErrNeg
  set term : ℝ := (∑ j ∈ Ioc (2 * n / (L * h1)) (n / L), (1 : ℝ) / (j : ℝ)) -
      (Real.log (((n / L : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (L : ℝ))) - Real.log ((h1 : ℝ) / 2)
  have heq : ((-dc : ℤ) : ℝ) / (L : ℝ) * term = -((dc : ℝ) / (L : ℝ) * term) := by push_cast; ring
  linarith

-- Concrete quadratic-cancellation error helpers (in units of `1 / STOT`, signed `ℤ`!)

end OMA.Finite542Modular
