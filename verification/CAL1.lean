import Mathlib

-- Audit revision CAL1-007. Explicit tail-set membership in the last unresolved theorem.

set_option autoImplicit false
set_option maxHeartbeats 150000
-- Proof-search candidates below may fail. No sorry/admit/axiom is introduced.
set_option maxRecDepth 1000

open Set Filter Topology
open scoped Topology

namespace Tokuron.CAL1

-- N starts at 0 in Lean; the PDF starts at 1. Reindex n ↦ n+1.
-- Convergence is the usual real filter convergence, not an extra axiom.
abbrev Lim (u : ℕ → ℝ) (a : ℝ) : Prop := Tendsto u atTop (𝓝 a)
abbrev Cluster (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (u ∘ φ) a
abbrev Bounded (u : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ n, |u n| ≤ M
abbrev PLim (f : ℝ → ℝ) (D : Set ℝ) (a L : ℝ) : Prop :=
  Tendsto f (𝓝[D \ {a}] a) (𝓝 L)

-- 1.3
#eval IO.println "CHECK CAL1_P_1_3"
theorem CAL1_P_1_3 {K : Type*} [Field K] (a b : K) :
    0*a = 0 ∧ (-a)*b = -(a*b) ∧ (a*b = 0 → a=0 ∨ b=0) := by
  exact ⟨zero_mul _, neg_mul _ _, fun h => mul_eq_zero.mp h⟩
#print axioms CAL1_P_1_3

-- 1.5
#eval IO.println "CHECK CAL1_P_1_5"
theorem CAL1_P_1_5 {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K) :
    (0<a → 0<b → 0<a*b) ∧ (a≠0 → 0<a^2) ∧
    (a<b → 0<c → a*c<b*c) ∧ (a<b → c<0 → b*c<a*c) := by
  exact ⟨mul_pos, sq_pos_of_ne_zero, mul_lt_mul_of_pos_right,
    mul_lt_mul_of_neg_right⟩
#print axioms CAL1_P_1_5

-- 1.8: independently replay the successful first batch.
#eval IO.println "CHECK CAL1_T_1_8"
theorem CAL1_T_1_8 {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) :
    0 ≤ |a| ∧ (|a| = 0 ↔ a = 0) ∧ |a * b| = |a| * |b| ∧
    |a+b| ≤ |a|+|b| ∧ |(|a|-|b|)| ≤ |a-b| := by
  refine ⟨abs_nonneg _, abs_eq_zero, abs_mul _ _, abs_add_le _ _, ?_⟩
  have h₁ : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using (abs_add_le (a-b) b)
  have h₂ : |b| ≤ |a-b|+|a| := by
    have h := abs_add_le (b-a) a
    rw [sub_add_cancel, abs_sub_comm b a] at h
    exact h
  rw [abs_le]
  constructor <;> linarith
#print axioms CAL1_T_1_8

#eval IO.println "CHECK CAL1_P_1_11"
theorem CAL1_P_1_11 : ¬ ∃ q : ℚ, q^2 = 2 := by
  rintro ⟨q,hq⟩
  have h : (q : ℝ)^2 = 2 := by exact_mod_cast hq
  have hs : |(q : ℝ)| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs]
    rw [h]
  have hir : Irrational (Real.sqrt 2) := by
    first | exact irrational_sqrt_two | exact Real.irrational_sqrt_two | exact?
  apply hir
  refine ⟨|q|, ?_⟩
  simpa using hs
#print axioms CAL1_P_1_11

#eval IO.println "CHECK CAL1_P_1_13"
theorem CAL1_P_1_13 {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c d : K) :
    |(|a-b|-|c-d|)| ≤ |a-c|+|b-d| := by
  calc
    _ ≤ |(a-b)-(c-d)| := (CAL1_T_1_8 (a-b) (c-d)).2.2.2.2
    _ = |(a-c)-(b-d)| := by congr 1 <;> ring
    _ ≤ _ := by
      simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le (a-c) (-(b-d)))
#print axioms CAL1_P_1_13

-- IsLUB encodes the PDF definition of least upper bound.
#eval IO.println "CHECK CAL1_P_2_3"
theorem CAL1_P_2_3 (A : Set ℝ) (s : ℝ) (hne : A.Nonempty)
    (hb : BddAbove A) :
    IsLUB A s ↔ (∀ a ∈ A, a ≤ s) ∧
      (∀ ε > 0, ∃ a ∈ A, s-ε < a) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro ε hε
    by_contra! hn
    have hu : s-ε ∈ upperBounds A := hn
    have := h.2 hu
    linarith
  · rintro ⟨hu,happrox⟩
    refine ⟨hu, ?_⟩
    intro t ht
    by_contra! h
    obtain ⟨a,ha,hat⟩ := happrox (s-t) (sub_pos.mpr h)
    have hta := ht ha
    linarith
#print axioms CAL1_P_2_3

#eval IO.println "CHECK CAL1_T_2_5"
theorem CAL1_T_2_5 :
    (∀ x : ℝ, ∃ n : ℕ, 0<n ∧ x < (n:ℝ)) ∧
    (∀ ε : ℝ, 0<ε → ∃ n : ℕ, 0<n ∧ 1/(n:ℝ)<ε) := by
  have hn (x : ℝ) : ∃ n : ℕ, 0<n ∧ x < (n:ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max x 0)
    have hpos : 0 < (n:ℝ) := lt_of_le_of_lt (le_max_right x 0) hn
    exact ⟨n, by exact_mod_cast hpos, lt_of_le_of_lt (le_max_left x 0) hn⟩
  refine ⟨hn, ?_⟩
  intro ε hε
  obtain ⟨n,hnpos,hnlt⟩ := hn (1/ε)
  have hnreal : 0 < (n:ℝ) := by exact_mod_cast hnpos
  refine ⟨n,hnpos, (div_lt_iff₀ hnreal).2 ?_⟩
  have := (div_lt_iff₀ hε).1 hnlt
  linarith
#print axioms CAL1_T_2_5

#eval IO.println "CHECK CAL1_C_2_6"
theorem CAL1_C_2_6 (a b : ℝ) (h : a<b) :
    ∃ q : ℚ, a < (q:ℝ) ∧ (q:ℝ) < b := by
  exact exists_rat_btwn h
#print axioms CAL1_C_2_6

#eval IO.println "CHECK CAL1_T_2_8"
theorem CAL1_T_2_8 (c : ℝ) (hc : 0<c) :
    ∃! s : ℝ, 0<s ∧ s^2=c := by
  refine ⟨Real.sqrt c, ⟨Real.sqrt_pos.2 hc, Real.sq_sqrt hc.le⟩, ?_⟩
  intro y hy
  have hs := Real.sqrt_pos.2 hc
  have hsq := Real.sq_sqrt hc.le
  have hfac : (y-Real.sqrt c)*(y+Real.sqrt c)=0 := by nlinarith [hy.2, hsq]
  rcases mul_eq_zero.mp hfac with h|h <;> linarith [hy.1]
#print axioms CAL1_T_2_8

#eval IO.println "CHECK CAL1_C_2_9"
theorem CAL1_C_2_9 (c : ℝ) (hc : 0<c) (m : ℕ) (hm : 0 < m) :
    ∃! s : ℝ, 0<s ∧ s^m=c := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  let s := c ^ (1 / (m:ℝ))
  have hs : 0<s := Real.rpow_pos_of_pos hc _
  have hp : s^m=c := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    have he : 1 / (m:ℝ) * (m:ℝ) = 1 := by field_simp
    rw [he, Real.rpow_one]
  refine ⟨s,⟨hs,hp⟩,?_⟩
  intro y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : y^m < s^m := by
      first | exact pow_lt_pow_left₀ h hy.1.le (Nat.ne_of_gt hm) | exact?
    linarith [hy.2,hp]
  · have hh : s^m < y^m := by
      first | exact pow_lt_pow_left₀ h hs.le (Nat.ne_of_gt hm) | exact?
    linarith [hy.2,hp]
#print axioms CAL1_C_2_9

#eval IO.println "CHECK CAL1_P_3_3"
theorem CAL1_P_3_3 (u : ℕ → ℝ) (a b : ℝ) (ha : Lim u a) :
    (Lim u b → a=b) ∧ Bounded u := by
  refine ⟨fun hb => tendsto_nhds_unique ha hb, ?_⟩
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp ha) 1 zero_lt_one
  let M := |a|+1+∑ k ∈ Finset.range N, |u k|
  refine ⟨M, ?_⟩
  intro n
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, |u k| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hn : N≤n
  · have hd := hN n hn
    rw [Real.dist_eq] at hd
    have htri := abs_add_le (u n-a) a
    rw [sub_add_cancel] at htri
    dsimp [M]
    linarith
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle : |u n| ≤ ∑ k ∈ Finset.range N, |u k| :=
      Finset.single_le_sum (f := fun k : ℕ => |u k|) (fun _ _ => abs_nonneg _) hmem
    dsimp [M]
    linarith [abs_nonneg a]
#print axioms CAL1_P_3_3

#eval IO.println "CHECK CAL1_T_3_4"
theorem CAL1_T_3_4 (u v : ℕ → ℝ) (a b : ℝ)
    (hu : Lim u a) (hv : Lim v b) :
    Lim (fun n=>u n+v n) (a+b) ∧ Lim (fun n=>u n-v n) (a-b) ∧
    Lim (fun n=>u n*v n) (a*b) ∧ Lim (fun n=>|u n|) |a| ∧
    (b≠0 → (∀ᶠ n in atTop, v n≠0) ∧ Lim (fun n=>u n/v n) (a/b)) := by
  refine ⟨hu.add hv,hu.sub hv,hu.mul hv, ?_, ?_⟩
  · exact (continuous_abs.continuousAt.tendsto.comp hu)
  · intro hb
    have he : ∀ᶠ n in atTop, v n≠0 := by
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv (|b|/2) (div_pos (abs_pos.mpr hb) (by norm_num))
      filter_upwards [eventually_ge_atTop N] with n hn
      intro hzero
      have hd := hN n hn
      rw [Real.dist_eq,hzero,zero_sub,abs_neg] at hd
      linarith [abs_pos.mpr hb]
    exact ⟨he,hu.div hv hb⟩
#print axioms CAL1_T_3_4

#eval IO.println "CHECK CAL1_T_3_5"
theorem CAL1_T_3_5 (u v w : ℕ → ℝ) (a b : ℝ)
    (hu : Lim u a) (hv : Lim v b) :
    ((∀ᶠ n in atTop, u n≤v n) → a≤b) ∧
    (a=b → (∀ n, u n≤w n ∧ w n≤v n) → Lim w a) := by
  refine ⟨fun h => le_of_tendsto_of_tendsto hu hv h, ?_⟩
  intro h hw
  subst b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hu hv
    (fun n => (hw n).1) (fun n => (hw n).2)
#print axioms CAL1_T_3_5

#eval IO.println "CHECK CAL1_T_4_2"
theorem CAL1_T_4_2 (u : ℕ → ℝ) :
    (Monotone u → BddAbove (range u) → Lim u (sSup (range u))) ∧
    (Antitone u → BddBelow (range u) → Lim u (sInf (range u))) := by
  constructor
  · intro hm hb
    exact tendsto_atTop_ciSup hm hb
  · intro hm hb
    exact tendsto_atTop_ciInf hm hb
#print axioms CAL1_T_4_2

-- 4.4: intersection, and uniqueness when lengths tend to zero.
-- CAL1-P-4.3: general ordered field, not specialized to ℝ.
-- The explicit epsilon definition avoids assuming order completeness.
#eval IO.println "CHECK CAL1_P_4_3"
theorem CAL1_P_4_3 {K : Type* } [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K]
    (hmono : ∀ u : ℕ → K, Monotone u → BddAbove (range u) →
      ∃ s : K, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - s| < ε)
    (A : Set K) (hne : A.Nonempty) (hb : BddAbove A) :
    ∃ s : K, IsLUB A s := by
  classical
  obtain ⟨a,ha⟩ := hne
  obtain ⟨b,hb⟩ := hb
  let step (p : K × K) : K × K :=
    let m := (p.1+p.2)/2
    if m ∈ upperBounds A then (p.1,m) else (m,p.2)
  let p : ℕ → K × K := Nat.rec (a-1,b) (fun _ q => step q)
  let l (n : ℕ) := (p n).1
  let r (n : ℕ) := (p n).2
  have hinv (n : ℕ) : l n ∉ upperBounds A ∧ r n ∈ upperBounds A := by
    induction n with
    | zero =>
      change a-1 ∉ upperBounds A ∧ b ∈ upperBounds A
      exact ⟨fun h => (not_le_of_gt (by linarith : a-1 < a)) (h ha),hb⟩
    | succ n ih =>
      change (step (p n)).1 ∉ upperBounds A ∧ (step (p n)).2 ∈ upperBounds A
      dsimp [step]
      split_ifs with h
      · exact ⟨ih.1,h⟩
      · exact ⟨h,ih.2⟩
  have hlr (n m : ℕ) : l n ≤ r m := by
    by_contra! h
    apply (hinv n).1
    intro x hx
    exact ((hinv m).2 hx).trans h.le
  have hstep (n : ℕ) : l n ≤ l (n+1) ∧ r (n+1) ≤ r n ∧
      r (n+1)-l (n+1)=(r n-l n)/2 := by
    have h := hlr n n
    change (p n).1 ≤ (p n).2 at h
    change (p n).1 ≤ (step (p n)).1 ∧ (step (p n)).2 ≤ (p n).2 ∧
      (step (p n)).2-(step (p n)).1=((p n).2-(p n).1)/2
    dsimp [step]
    split_ifs
    · change (p n).1 ≤ (p n).1 ∧ ((p n).1 + (p n).2)/2 ≤ (p n).2 ∧
        ((p n).1 + (p n).2)/2 - (p n).1 = ((p n).2 - (p n).1)/2
      exact ⟨le_rfl, by linarith, by ring⟩
    · change (p n).1 ≤ ((p n).1 + (p n).2)/2 ∧ (p n).2 ≤ (p n).2 ∧
        (p n).2 - ((p n).1 + (p n).2)/2 = ((p n).2 - (p n).1)/2
      exact ⟨by linarith, le_rfl, by ring⟩
  have hlm : Monotone l := monotone_nat_of_le_succ (fun n => (hstep n).1)
  have hrm : Monotone (fun n => -r n) :=
    monotone_nat_of_le_succ (fun n => neg_le_neg (hstep n).2.1)
  obtain ⟨z,hz⟩ := hmono l hlm ⟨r 0,by rintro _ ⟨n,rfl⟩; exact hlr n 0⟩
  obtain ⟨w,hw⟩ := hmono (fun n => -r n) hrm
    ⟨-l 0,by rintro _ ⟨n,rfl⟩; exact neg_le_neg (hlr 0 n)⟩
  have hzw : z+w=0 := by
    by_contra hne
    let e := |z+w|/8
    have he : 0 < e := div_pos (abs_pos.mpr hne) (by norm_num)
    obtain ⟨N,hN⟩ := hz e he
    obtain ⟨M,hM⟩ := hw e he
    let k := max N M
    have hkN : N ≤ k := le_max_left _ _
    have hkM : M ≤ k := le_max_right _ _
    have h1 := abs_lt.mp (hN k hkN)
    have h2 := abs_lt.mp (hM k hkM)
    have h3 := abs_lt.mp (hN (k+1) (by omega))
    have h4 := abs_lt.mp (hM (k+1) (by omega))
    have hs := (hstep k).2.2
    change -e < -r k-w ∧ -r k-w < e at h2
    change -e < -r (k+1)-w ∧ -r (k+1)-w < e at h4
    rcases lt_or_gt_of_ne hne with h|h
    · have heq : e=-(z+w)/8 := by dsimp [e]; rw [abs_of_neg h]
      linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
    · have heq : e=(z+w)/8 := by dsimp [e]; rw [abs_of_pos h]
      linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
  refine ⟨z,?_,?_⟩
  · intro x hx
    by_contra! hh
    obtain ⟨N,hN⟩ := hw ((x-z)/2) (by linarith)
    have h := abs_lt.mp (hN N le_rfl)
    change -((x-z)/2) < -r N-w ∧ -r N-w < (x-z)/2 at h
    have hr := (hinv N).2 hx
    linarith [h.1]
  · intro t ht
    by_contra! hh
    obtain ⟨N,hN⟩ := hz ((z-t)/2) (by linarith)
    have h := abs_lt.mp (hN N le_rfl)
    apply (hinv N).1
    intro x hx
    have hxt := ht hx
    linarith [h.1]
#print axioms CAL1_P_4_3

#eval IO.println "CHECK CAL1_T_4_4"
theorem CAL1_T_4_4 (a b : ℕ → ℝ) (hab : ∀ n, a n≤b n)
    (hnest : ∀ n, Icc (a (n+1)) (b (n+1)) ⊆ Icc (a n) (b n)) :
    (∃ x : ℝ, ∀ n, x ∈ Icc (a n) (b n)) ∧
    (Lim (fun n=>b n-a n) 0 →
      ∃! x : ℝ, ∀ n, x ∈ Icc (a n) (b n)) := by
  have ham : Monotone a := monotone_nat_of_le_succ (fun n =>
    (hnest n ⟨le_rfl, hab (n+1)⟩).1)
  have hbm : Antitone b := antitone_nat_of_succ_le (fun n =>
    (hnest n ⟨hab (n+1), le_rfl⟩).2)
  have hall (n m : ℕ) : a n ≤ b m := by
    by_cases h : n ≤ m
    · exact (ham h).trans (hab m)
    · exact (hab n).trans (hbm (by omega))
  have hbdd : BddAbove (range a) := ⟨b 0, by
    rintro _ ⟨n,rfl⟩; exact hall n 0⟩
  let x := sSup (range a)
  have hx : ∀ n, x ∈ Icc (a n) (b n) := by
    intro n
    refine ⟨le_csSup hbdd (mem_range_self n), csSup_le ⟨a 0,mem_range_self 0⟩ ?_⟩
    rintro _ ⟨m,rfl⟩
    exact hall m n
  refine ⟨⟨x,hx⟩, ?_⟩
  intro hlim
  refine ⟨x,hx,?_⟩
  intro y hy
  by_contra hne
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim |y-x| (abs_pos.mpr (sub_ne_zero.mpr hne))
  have h := hN N le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (hab N))] at h
  have hyN := hy N
  have hxN := hx N
  have hleft : y-x ≤ b N-a N := by linarith [hyN.2,hxN.1]
  have hright : -(y-x) ≤ b N-a N := by linarith [hyN.1,hxN.2]
  have habs : |y-x| ≤ b N-a N := abs_le.mpr ⟨by linarith, hleft⟩
  linarith
#print axioms CAL1_T_4_4

#eval IO.println "CHECK CAL1_P_5_2"
theorem CAL1_P_5_2 (u : ℕ → ℝ) (a : ℝ) (φ : ℕ → ℕ)
    (hu : Lim u a) (hφ : StrictMono φ) :
    Lim (u ∘ φ) a := by
  exact hu.comp hφ.tendsto_atTop
#print axioms CAL1_P_5_2

#eval IO.println "CHECK CAL1_T_5_4"
theorem CAL1_T_5_4 (u : ℕ → ℝ) (hu : Bounded u) :
    ∃ a : ℝ, Cluster u a := by
  obtain ⟨M,hM⟩ := hu
  have hm (n : ℕ) : u n ∈ Icc (-M) M := abs_le.mp (hM n)
  obtain ⟨a,ha,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨a,φ,hφ,hlim⟩
#print axioms CAL1_T_5_4

#eval IO.println "CHECK CAL1_P_5_6"
theorem CAL1_P_5_6 (u : ℕ → ℝ) (a : ℝ) :
    Cluster u a ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n≥N, |u n-a|<ε := by
  constructor
  · rintro ⟨φ,hφ,hlim⟩ ε he N
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hlim ε he
    let k := max M N
    have hk : k≤φ k := hφ.id_le k
    exact ⟨φ k, (le_max_right M N).trans hk,
      by simpa [Real.dist_eq,Function.comp_def] using hM k (le_max_left M N)⟩
  · intro h
    classical
    let choose (k N : ℕ) : ℕ :=
      Classical.choose (h (1/((k:ℝ)+1)) (by positivity) N)
    have hc (k N : ℕ) := Classical.choose_spec
      (h (1/((k:ℝ)+1)) (by positivity) N)
    let φ : ℕ → ℕ := Nat.rec (choose 0 0) (fun k p => choose (k+1) (p+1))
    have hp (k : ℕ) : |u (φ k)-a| < 1/((k:ℝ)+1) := by
      cases k with
      | zero => exact (hc 0 0).2
      | succ k => exact (hc (k+1) (φ k+1)).2
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun k => by
      change φ k < choose (k+1) (φ k+1)
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (hc (k+1) (φ k+1)).1)
    refine ⟨φ,hφ,Metric.tendsto_atTop.mpr ?_⟩
    intro ε he
    obtain ⟨N,hN,hNe⟩ := CAL1_T_2_5.2 ε he
    refine ⟨N,?_⟩
    intro n hn
    have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
    have hnR : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hbound : 1/((n:ℝ)+1) ≤ 1/(N:ℝ) :=
      one_div_le_one_div_of_le hNr (by linarith)
    rw [Real.dist_eq]
    exact (hp n).trans_le (hbound.trans hNe.le)
#print axioms CAL1_P_5_6

#eval IO.println "CHECK CAL1_T_5_7"
theorem CAL1_T_5_7 (u : ℕ → ℝ) (a : ℝ) (hb : Bounded u)
    (hu : ∀ b, Cluster u b → b=a) : Lim u a := by
  by_contra h
  change ¬ Tendsto u atTop (𝓝 a) at h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε,he,hbad⟩ := h
  classical
  let pick (N : ℕ) := Classical.choose (hbad N)
  have hp (N : ℕ) := Classical.choose_spec (hbad N)
  let φ : ℕ → ℕ := Nat.rec (pick 0) (fun _ p => pick (p+1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun k => by
    change φ k < pick (φ k+1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hp (φ k+1)).1)
  have hbad' (k : ℕ) : ε ≤ dist (u (φ k)) a := by
    cases k with
    | zero => exact (hp 0).2
    | succ k => exact (hp (φ k+1)).2
  obtain ⟨M,hM⟩ := hb
  obtain ⟨b,ψ,hψ,hlim⟩ := CAL1_T_5_4 (u ∘ φ) ⟨M,fun n=>hM (φ n)⟩
  have hba := hu b ⟨φ ∘ ψ,hφ.comp hψ, hlim⟩
  subst b
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim ε he
  exact (not_lt_of_ge (hbad' (ψ N))) (hN N le_rfl)
#print axioms CAL1_T_5_7

#eval IO.println "CHECK CAL1_T_6_2"
theorem CAL1_T_6_2 (u : ℕ → ℝ) :
    (∃ a, Lim u a) ↔ CauchySeq u := by
  constructor
  · rintro ⟨a,ha⟩
    exact ha.cauchySeq
  · intro h
    exact cauchySeq_tendsto_of_complete h
#print axioms CAL1_T_6_2

-- CAL1-T-6.5: tails, their limits, extremal cluster values.
#eval IO.println "CHECK CAL1_T_6_5"
theorem CAL1_T_6_5 (u : ℕ → ℝ) (hb : Bounded u) :
    ∃ U L : ℝ,
      Lim (fun n => sSup (u '' {k : ℕ | n ≤ k})) U ∧
      Lim (fun n => sInf (u '' {k : ℕ | n ≤ k})) L ∧
      IsGreatest {a : ℝ | Cluster u a} U ∧
      IsLeast {a : ℝ | Cluster u a} L ∧
      ((∃ a : ℝ, Lim u a) ↔ U = L) := by
  obtain ⟨M,hM⟩ := hb
  let S (n : ℕ) := u '' {k : ℕ | n ≤ k}
  let up (n : ℕ) := sSup (S n)
  let lo (n : ℕ) := sInf (S n)
  have hmem (n k : ℕ) (h : n ≤ k) : u k ∈ S n := by
    change u k ∈ u '' {j : ℕ | n ≤ j}
    exact ⟨k, (show k ∈ {j : ℕ | n ≤ j} from h), rfl⟩
  have hne (n : ℕ) : (S n).Nonempty := ⟨u n, hmem n n (le_refl n)⟩
  have hba (n : ℕ) : BddAbove (S n) := ⟨M,by
    rintro _ ⟨k,hk,rfl⟩
    exact (abs_le.mp (hM k)).2⟩
  have hbb (n : ℕ) : BddBelow (S n) := ⟨-M,by
    rintro _ ⟨k,hk,rfl⟩
    exact (abs_le.mp (hM k)).1⟩
  have hsub {n m : ℕ} (h : n ≤ m) : S m ⊆ S n := by
    rintro _ ⟨k,hk,rfl⟩
    exact hmem n k (h.trans (show m ≤ k from hk))
  have hupper (n k : ℕ) (h : n ≤ k) : u k ≤ up n :=
    le_csSup (hba n) (hmem n k h)
  have hlower (n k : ℕ) (h : n ≤ k) : lo n ≤ u k :=
    csInf_le (hbb n) (hmem n k h)
  have ham : Antitone up := fun n m h => csSup_le_csSup (hba n) (hne m) (hsub h)
  have hlm : Monotone lo := fun n m h => csInf_le_csInf (hbb n) (hne m) (hsub h)
  have hUbb : BddBelow (range up) := ⟨-M,by
    rintro _ ⟨n,rfl⟩
    exact ((abs_le.mp (hM n)).1).trans (hupper n n le_rfl)⟩
  have hLba : BddAbove (range lo) := ⟨M,by
    rintro _ ⟨n,rfl⟩
    exact (hlower n n le_rfl).trans ((abs_le.mp (hM n)).2)⟩
  let U := sInf (range up)
  let L := sSup (range lo)
  have hU : Lim up U := (CAL1_T_4_2 up).2 ham hUbb
  have hL : Lim lo L := (CAL1_T_4_2 lo).1 hlm hLba
  have hUc : Cluster u U := by
    apply (CAL1_P_5_6 u U).2
    intro ε he N
    obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp hU ε he
    let k := max n N
    have h := hn k (le_max_left _ _)
    rw [Real.dist_eq,abs_lt] at h
    obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup (hne k) (show U-ε < up k by linarith [h.1])
    obtain ⟨j,hj,rfl⟩ := hy
    have hjle : k ≤ j := hj
    have hj' := hupper k j hjle
    exact ⟨j,(le_max_right n N).trans hjle,abs_lt.mpr ⟨by linarith,by linarith [h.2]⟩⟩
  have hLc : Cluster u L := by
    apply (CAL1_P_5_6 u L).2
    intro ε he N
    obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp hL ε he
    let k := max n N
    have h := hn k (le_max_left _ _)
    rw [Real.dist_eq,abs_lt] at h
    obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt (hne k) (show lo k < L+ε by linarith [h.2])
    obtain ⟨j,hj,rfl⟩ := hy
    have hjle : k ≤ j := hj
    have hj' := hlower k j hjle
    exact ⟨j,(le_max_right n N).trans hjle,abs_lt.mpr ⟨by linarith [h.1],by linarith⟩⟩
  have hgreat : IsGreatest {a : ℝ | Cluster u a} U := by
    refine ⟨hUc,?_⟩
    rintro x ⟨φ,hφ,hx⟩
    exact le_of_tendsto_of_tendsto hx (hU.comp hφ.tendsto_atTop)
      (Eventually.of_forall (fun n => hupper (φ n) (φ n) le_rfl))
  have hleast : IsLeast {a : ℝ | Cluster u a} L := by
    refine ⟨hLc,?_⟩
    rintro x ⟨φ,hφ,hx⟩
    exact le_of_tendsto_of_tendsto (hL.comp hφ.tendsto_atTop) hx
      (Eventually.of_forall (fun n => hlower (φ n) (φ n) le_rfl))
  refine ⟨U,L,hU,hL,hgreat,hleast,?_⟩
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨φ,hφ,hφU⟩ := hUc
    obtain ⟨ψ,hψ,hψL⟩ := hLc
    exact (tendsto_nhds_unique hφU (hx.comp hφ.tendsto_atTop)).trans
      (tendsto_nhds_unique (hx.comp hψ.tendsto_atTop) hψL)
  · intro he
    refine ⟨L,?_⟩
    have hU' : Lim up L := he ▸ hU
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU'
      (fun n => hlower n n le_rfl) (fun n => hupper n n le_rfl)
#print axioms CAL1_T_6_5

-- 7.4: exact punctured-domain formulation. The accumulation-point
-- assumption is unnecessary for the sequential equivalence itself.
-- Direct epsilon-delta sequential criterion (also used in 8.2).
theorem RelativeSequentialLimit (f : ℝ → ℝ) (D : Set ℝ) (a L : ℝ) :
    Tendsto f (𝓝[D] a) (𝓝 L) ↔
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ D) → Lim u a → Lim (f ∘ u) L := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h u hu hlim
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨δ,hd,hδ⟩ := h ε he
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim δ hd
    exact ⟨N, fun n hn => hδ (hu n) (hN n hn)⟩
  · intro h
    classical
    by_contra hn
    push Not at hn
    obtain ⟨ε,he,hbad⟩ := hn
    have hh (n : ℕ) := hbad (1 / ((n : ℝ) + 1)) (by positivity)
    choose u hu hd hbad' using hh
    have hlim : Lim u a := by
      apply Metric.tendsto_atTop.mpr
      intro δ hδ
      obtain ⟨N,hN,hNδ⟩ := CAL1_T_2_5.2 δ hδ
      refine ⟨N, ?_⟩
      intro n hn
      have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
      have hle : 1 / ((n : ℝ)+1) ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hNR (by linarith)
      exact (hd n).trans_le (hle.trans hNδ.le)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (h u hu hlim) ε he
    exact (not_lt_of_ge (hbad' N)) (hN N le_rfl)

#eval IO.println "CHECK CAL1_T_7_4"
theorem CAL1_T_7_4 (f : ℝ → ℝ) (D : Set ℝ) (a L : ℝ) :
    PLim f D a L ↔
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ D \ {a}) → Lim u a → Lim (f ∘ u) L := by
  exact RelativeSequentialLimit f (D \ {a}) a L
#print axioms CAL1_T_7_4

-- CAL1-C-7.5: punctured relative neighborhood; nontriviality is the
-- accumulation-point condition in filter language.
#eval IO.println "CHECK CAL1_C_7_5"
theorem CAL1_C_7_5 (f g w : ℝ → ℝ) (D : Set ℝ) (a A B : ℝ)
    [NeBot (𝓝[D \ {a}] a)]
    (hf : PLim f D a A) (hg : PLim g D a B) :
    (∀ L, PLim f D a L → A = L) ∧
    PLim (fun x => f x + g x) D a (A+B) ∧
    PLim (fun x => f x * g x) D a (A*B) ∧
    (B ≠ 0 → (∀ᶠ x in 𝓝[D \ {a}] a, g x ≠ 0) ∧
      PLim (fun x => f x / g x) D a (A/B)) ∧
    ((∀ᶠ x in 𝓝[D \ {a}] a, f x ≤ g x) → A ≤ B) ∧
    (A=B → (∀ᶠ x in 𝓝[D \ {a}] a, f x ≤ w x ∧ w x ≤ g x) →
      PLim w D a A) := by
  refine ⟨fun L h => tendsto_nhds_unique hf h, hf.add hg, hf.mul hg, ?_, ?_, ?_⟩
  · intro hB
    refine ⟨?_, hf.div hg hB⟩
    exact hg.eventually_ne hB
  · exact fun h => le_of_tendsto_of_tendsto hf hg h
  · intro h hw
    subst B
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg
      (hw.mono fun _ hx => hx.1) (hw.mono fun _ hx => hx.2)
#print axioms CAL1_C_7_5

#eval IO.println "CHECK CAL1_P_8_2"
theorem CAL1_P_8_2 (f : ℝ → ℝ) (D : Set ℝ) (a : ℝ) (ha : a∈D) :
    ContinuousWithinAt f D a ↔
      ∀ u : ℕ → ℝ, (∀ n, u n∈D) → Lim u a → Lim (f ∘ u) (f a) := by
  exact RelativeSequentialLimit f D a (f a)
#print axioms CAL1_P_8_2

#eval IO.println "CHECK CAL1_T_8_3"
theorem CAL1_T_8_3 (f g : ℝ → ℝ) (D : Set ℝ) (a : ℝ)
    (hf : ContinuousWithinAt f D a) (hg : ContinuousWithinAt g D a) :
    ContinuousWithinAt (fun x=>f x+g x) D a ∧
    ContinuousWithinAt (fun x=>f x-g x) D a ∧
    ContinuousWithinAt (fun x=>f x*g x) D a ∧
    ContinuousWithinAt (fun x=>|f x|) D a ∧
    (g a≠0 → (∀ᶠ x in 𝓝[D] a, g x≠0) ∧
      ContinuousWithinAt (fun x=>f x/g x) D a) := by
  refine ⟨hf.add hg,hf.sub hg,hf.mul hg,continuous_abs.continuousAt.comp_continuousWithinAt hf,?_⟩
  intro h
  refine ⟨?_,hf.div hg h⟩
  first | exact hg.eventually_ne h | exact?
#print axioms CAL1_T_8_3

#eval IO.println "CHECK CAL1_T_8_4"
theorem CAL1_T_8_4 (f g : ℝ → ℝ) (D E : Set ℝ) (a : ℝ)
    (hm : MapsTo f D E) (hf : ContinuousWithinAt f D a)
    (hg : ContinuousWithinAt g E (f a)) :
    ContinuousWithinAt (g ∘ f) D a := by
  exact hg.comp hf hm
#print axioms CAL1_T_8_4

-- CAL1-T-8.7: g is the inverse on the image (outside it is irrelevant).
#eval IO.println "CHECK CAL1_T_8_7"
theorem CAL1_T_8_7 (f g : ℝ → ℝ) (I : Set ℝ)
    (hi : OrdConnected I) (hf : ContinuousOn f I)
    (hm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hg : ∀ x ∈ I, g (f x) = x) :
    ContinuousOn g (f '' I) := by
  classical
  rintro _ ⟨x,hx,rfl⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  let dl := if x-ε ∈ I then |f (x-ε)-f x| else 1
  let dr := if x+ε ∈ I then |f (x+ε)-f x| else 1
  have hne (y : ℝ) (hy : y∈I) (h : y≠x) : f y≠f x := by
    intro hh
    apply h
    calc
      y = g (f y) := (hg y hy).symm
      _ = g (f x) := congrArg g hh
      _ = x := hg x hx
  have hdl : 0 < dl := by
    dsimp [dl]
    split_ifs with h
    · exact abs_pos.mpr (sub_ne_zero.mpr (hne _ h (by linarith)))
    · norm_num
  have hdr : 0 < dr := by
    dsimp [dr]
    split_ifs with h
    · exact abs_pos.mpr (sub_ne_zero.mpr (hne _ h (by linarith)))
    · norm_num
  refine ⟨min dl dr,lt_min hdl hdr,?_⟩
  rintro _ ⟨z,hz,rfl⟩ hd
  rw [Real.dist_eq,hg z hz,hg x hx,abs_lt]
  rw [Real.dist_eq] at hd
  have hl : |f z-f x| < dl := hd.trans_le (min_le_left _ _)
  have hr : |f z-f x| < dr := hd.trans_le (min_le_right _ _)
  constructor
  · by_contra! hh
    have hh' : z ≤ x-ε := by linarith
    have hleft : x-ε ∈ I := hi.out hz hx ⟨hh',by linarith⟩
    dsimp [dl] at hl
    rw [if_pos hleft] at hl
    rcases hm with hm|hm
    · have h₁ := hm.monotoneOn hz hleft hh'
      have h₂ := hm hleft hx (by linarith : x-ε<x)
      rw [abs_of_nonpos (by linarith : f z-f x≤0),
          abs_of_nonpos (by linarith : f (x-ε)-f x≤0)] at hl
      linarith
    · have h₁ := hm.antitoneOn hz hleft hh'
      have h₂ := hm hleft hx (by linarith : x-ε<x)
      rw [abs_of_nonneg (by linarith : 0≤f z-f x),
          abs_of_nonneg (by linarith : 0≤f (x-ε)-f x)] at hl
      linarith
  · by_contra! hh
    have hh' : x+ε ≤ z := by linarith
    have hright : x+ε ∈ I := hi.out hx hz ⟨by linarith,hh'⟩
    dsimp [dr] at hr
    rw [if_pos hright] at hr
    rcases hm with hm|hm
    · have h₁ := hm.monotoneOn hright hz hh'
      have h₂ := hm hx hright (by linarith : x<x+ε)
      rw [abs_of_nonneg (by linarith : 0≤f z-f x),
          abs_of_nonneg (by linarith : 0≤f (x+ε)-f x)] at hr
      linarith
    · have h₁ := hm.antitoneOn hright hz hh'
      have h₂ := hm hx hright (by linarith : x<x+ε)
      rw [abs_of_nonpos (by linarith : f z-f x≤0),
          abs_of_nonpos (by linarith : f (x+ε)-f x≤0)] at hr
      linarith
#print axioms CAL1_T_8_7

#eval IO.println "CHECK CAL1_P_8_9"
theorem CAL1_P_8_9 (f : ℝ → ℝ) (D : Set ℝ) (a : ℝ)
    (hf : ContinuousWithinAt f D a) (hp : 0<f a) :
    ∃ δ > 0, ∀ x∈D, |x-a|<δ → 0<f x := by
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp hf (f a/2) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro x hx hxa
  have h := hh hx (by simpa [Real.dist_eq] using hxa)
  rw [Real.dist_eq,abs_lt] at h
  linarith
#print axioms CAL1_P_8_9

#eval IO.println "CHECK CAL1_T_9_1"
theorem CAL1_T_9_1 (f : ℝ → ℝ) (a b : ℝ) (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ u∈Icc a b, ∃ v∈Icc a b, ∀ x∈Icc a b, f u≤f x ∧ f x≤f v := by
  have hn : (Icc a b).Nonempty := ⟨a,le_rfl,hab⟩
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn hn hf
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hf
  exact ⟨u,hu,v,hv,fun x hx=>⟨hmin hx,hmax hx⟩⟩
#print axioms CAL1_T_9_1

#eval IO.println "CHECK CAL1_T_9_2"
theorem CAL1_T_9_2 (f : ℝ → ℝ) (a b c : ℝ) (hab : a≤b)
    (hf : ContinuousOn f (Icc a b))
    (hc : c ∈ uIcc (f a) (f b)) :
    ∃ x∈Icc a b, f x=c := by
  rcases le_total (f a) (f b) with h|h
  · rw [uIcc_of_le h] at hc
    exact intermediate_value_Icc hab hf hc
  · rw [uIcc_of_ge h] at hc
    first | exact intermediate_value_Icc' hab hf hc | exact?
#print axioms CAL1_T_9_2

#eval IO.println "CHECK CAL1_C_9_3"
theorem CAL1_C_9_3 (f : ℝ → ℝ) (I : Set ℝ)
    (hi : OrdConnected I) (hf : ContinuousOn f I) :
    OrdConnected (f '' I) ∧
    (∀ a b : ℝ, a≤b → I=Icc a b →
      ∃ u∈I, ∃ v∈I, IsLeast (f '' I) (f u) ∧
        IsGreatest (f '' I) (f v) ∧ f '' I=Icc (f u) (f v)) := by
  have hconn : IsPreconnected I := hi.isPreconnected
  have himage : IsPreconnected (f '' I) := hconn.image f hf
  have ho : OrdConnected (f '' I) := himage.ordConnected
  refine ⟨ho, ?_⟩
  intro a b hab hI
  subst I
  obtain ⟨u,hu,v,hv,hminmax⟩ := CAL1_T_9_1 f a b hab hf
  have hl : IsLeast (f '' Icc a b) (f u) := ⟨mem_image_of_mem f hu, by
    rintro _ ⟨x,hx,rfl⟩; exact (hminmax x hx).1⟩
  have hh : IsGreatest (f '' Icc a b) (f v) := ⟨mem_image_of_mem f hv, by
    rintro _ ⟨x,hx,rfl⟩; exact (hminmax x hx).2⟩
  refine ⟨u,hu,v,hv,hl,hh,Subset.antisymm ?_ (ho.out hl.1 hh.1)⟩
  intro x hx
  exact ⟨hl.2 hx,hh.2 hx⟩
#print axioms CAL1_C_9_3

-- CAL1-T-10.4: both directions, exactly the sequential criterion.
#eval IO.println "CHECK CAL1_T_10_4"
theorem CAL1_T_10_4 (f : ℝ → ℝ) (D : Set ℝ) :
    UniformContinuousOn f D ↔
      ∀ u v : ℕ → ℝ, (∀ n, u n ∈ D) → (∀ n, v n ∈ D) →
        Lim (fun n => u n-v n) 0 → Lim (fun n => f (u n)-f (v n)) 0 := by
  constructor
  · intro hf u v hu hv hlim
    unfold Lim at hlim ⊢
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε he
    obtain ⟨δ,hδ,hfδ⟩ := Metric.uniformContinuousOn_iff.mp hf ε he
    obtain ⟨N,hN⟩ := hlim δ hδ
    refine ⟨N,?_⟩
    intro n hn
    have h := hN n hn
    rw [Real.dist_eq,sub_zero] at h
    have hf' := hfδ (u n) (hu n) (v n) (hv n) (by simpa [Real.dist_eq] using h)
    simpa [Real.dist_eq] using hf'
  · intro hs
    classical
    by_contra hn
    rw [Metric.uniformContinuousOn_iff] at hn
    push_neg at hn
    obtain ⟨ε,hε,hbad⟩ := hn
    have hh (n : ℕ) := hbad (1/((n:ℝ)+1)) (by positivity)
    choose u hu v hv hdist hbad' using hh
    have hlim : Lim (fun n => u n-v n) 0 := by
      unfold Lim
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N,hN,hNδ⟩ := CAL1_T_2_5.2 δ hδ
      refine ⟨N,?_⟩
      intro n hn
      have hnR : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
      have hb : 1/((n:ℝ)+1) ≤ 1/(N:ℝ) :=
        one_div_le_one_div_of_le hNR (by linarith)
      have hd := hdist n
      rw [Real.dist_eq] at hd
      simpa [Real.dist_eq] using (hd.trans_le (hb.trans hNδ.le))
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hs u v hu hv hlim) ε hε
    have h := hN N le_rfl
    have hb := hbad' N
    rw [Real.dist_eq] at hb
    rw [Real.dist_eq,sub_zero] at h
    exact (not_lt_of_ge hb) h
#print axioms CAL1_T_10_4

#eval IO.println "CHECK CAL1_T_10_5"
theorem CAL1_T_10_5 (f : ℝ → ℝ) (a b : ℝ)
    (hf : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) := by
  exact isCompact_Icc.uniformContinuousOn_of_continuous hf
#print axioms CAL1_T_10_5

#eval IO.println "CHECK CAL1_P_10_7"
theorem CAL1_P_10_7 (f : ℝ → ℝ) (D : Set ℝ)
    (hf : UniformContinuousOn f D) (u : ℕ → ℝ) (hu : ∀ n, u n∈D)
    (hc : CauchySeq u) : CauchySeq (f ∘ u) := by
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hf ε he
  obtain ⟨N,hN⟩ := hc δ hδ
  exact ⟨N,fun m hm n hn=>h (u m) (hu m) (u n) (hu n) (hN m hm n hn)⟩
#print axioms CAL1_P_10_7

-- CAL1-P-11.2: a local equality is used since the PDF function is local.
#eval IO.println "CHECK CAL1_P_11_2"
theorem CAL1_P_11_2 (f : ℝ → ℝ) (a A : ℝ) :
    HasDerivAt f A a ↔
      ∃ η : ℝ → ℝ, Tendsto η (𝓝[≠] (0:ℝ)) (𝓝 0) ∧
        (∀ᶠ h in 𝓝 (0:ℝ), f (a+h)=f a+A*h+h*η h) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  constructor
  · intro h
    let η : ℝ → ℝ := fun t => t⁻¹ * (f (a+t)-f a)-A
    have hq : Tendsto (fun t : ℝ => t⁻¹ * (f (a+t)-f a)) (𝓝[≠] 0) (𝓝 A) := by
      simpa only [smul_eq_mul] using h
    have hη : Tendsto η (𝓝[≠] 0) (𝓝 0) := by
      simpa [η] using hq.sub (tendsto_const_nhds (x := A))
    refine ⟨η,hη,Eventually.of_forall ?_⟩
    intro t
    by_cases ht : t=0
    · simp [ht]
    · dsimp [η]
      field_simp [ht]
      <;> ring
  · rintro ⟨η,hη,heq⟩
    have hA : Tendsto (fun t : ℝ => A+η t) (𝓝[≠] 0) (𝓝 A) := by
      simpa using (tendsto_const_nhds (x := A)).add hη
    apply hA.congr'
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a := (0:ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht ht'
    have hn : t≠0 := by simpa using ht'
    rw [ht,smul_eq_mul]
    field_simp [hn]
    <;> ring
#print axioms CAL1_P_11_2

#eval IO.println "CHECK CAL1_C_11_3"
theorem CAL1_C_11_3 (f : ℝ → ℝ) (a A : ℝ)
    (hf : HasDerivAt f A a) : ContinuousAt f a := hf.continuousAt
#print axioms CAL1_C_11_3

#eval IO.println "CHECK CAL1_T_11_5"
theorem CAL1_T_11_5 (f g : ℝ → ℝ) (a A B c : ℝ)
    (hf : HasDerivAt f A a) (hg : HasDerivAt g B a) :
    HasDerivAt (fun x=>f x+g x) (A+B) a ∧
    HasDerivAt (fun x=>f x*g x) (A*g a+f a*B) a ∧
    (g a≠0 → HasDerivAt (fun x=>f x/g x)
      ((A*g a-f a*B)/(g a)^2) a) ∧
    HasDerivAt (fun x=>c*f x) (c*A) a := by
  exact ⟨hf.add hg,hf.mul hg,fun h=>hf.div hg h,hf.const_mul c⟩
#print axioms CAL1_T_11_5

#eval IO.println "CHECK CAL1_T_11_6"
theorem CAL1_T_11_6 (f g : ℝ → ℝ) (a A B : ℝ)
    (hf : HasDerivAt f A a) (hg : HasDerivAt g B (f a)) :
    HasDerivAt (g ∘ f) (B*A) a := by
  exact hg.comp a hf
#print axioms CAL1_T_11_6

-- CAL1-T-11.7: inverse defined on f(I), with arbitrary extension.
#eval IO.println "CHECK CAL1_T_11_7"
theorem CAL1_T_11_7 (f g : ℝ → ℝ) (I : Set ℝ) (a A : ℝ)
    (hi : OrdConnected I) (ho : IsOpen I) (ha : a ∈ I)
    (hf : ContinuousOn f I) (hm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hinv : ∀ x ∈ I, g (f x) = x)
    (hd : HasDerivAt f A a) (hA : A ≠ 0) :
    HasDerivAt g (1/A) (f a) := by
  have hga : g (f a)=a := hinv a ha
  have hgc : ContinuousOn g (f '' I) := CAL1_T_8_7 f g I hi hf hm hinv
  obtain ⟨r,hr,hrI⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  have hl : a-r/2 ∈ I := hrI (by
    rw [Metric.mem_ball,Real.dist_eq]
    rw [show a-r/2-a = -(r/2) by ring, abs_neg,abs_of_pos (by linarith : 0<r/2)]
    linarith)
  have hu : a+r/2 ∈ I := hrI (by
    rw [Metric.mem_ball,Real.dist_eq]
    rw [show a+r/2-a = r/2 by ring,abs_of_pos (by linarith : 0<r/2)]
    linarith)
  have himage : OrdConnected (f '' I) := (CAL1_C_9_3 f I hi hf).1
  have hn : f '' I ∈ 𝓝 (f a) := by
    rcases hm with hm|hm
    · have h₁ := hm hl ha (by linarith : a-r/2<a)
      have h₂ := hm ha hu (by linarith : a<a+r/2)
      exact mem_of_superset (isOpen_Ioo.mem_nhds ⟨h₁,h₂⟩)
        (fun _ ht => himage.out (mem_image_of_mem f hl) (mem_image_of_mem f hu) ⟨ht.1.le,ht.2.le⟩)
    · have h₁ := hm hl ha (by linarith : a-r/2<a)
      have h₂ := hm ha hu (by linarith : a<a+r/2)
      exact mem_of_superset (isOpen_Ioo.mem_nhds ⟨h₂,h₁⟩)
        (fun _ ht => himage.out (mem_image_of_mem f hu) (mem_image_of_mem f hl) ⟨ht.1.le,ht.2.le⟩)
  have hgat : ContinuousAt g (f a) :=
    (hgc _ (mem_image_of_mem f ha)).continuousAt hn
  have hfg : ∀ᶠ y in 𝓝 (f a), f (g y)=y := by
    filter_upwards [hn] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [hinv z hz]
  have hd' : HasDerivAt f A (g (f a)) := by rw [hga]; exact hd
  simpa only [one_div] using HasDerivAt.of_local_left_inverse hgat hd' hA hfg
#print axioms CAL1_T_11_7

#eval IO.println "CHECK CAL1_P_11_12"
theorem CAL1_P_11_12 (x : ℝ) :
    HasDerivAt Real.sin (Real.cos x) x ∧
    HasDerivAt Real.cos (-Real.sin x) x := by
  exact ⟨Real.hasDerivAt_sin x,Real.hasDerivAt_cos x⟩
#print axioms CAL1_P_11_12

#eval IO.println "CHECK CAL1_P_12_2"
theorem CAL1_P_12_2 (f : ℝ → ℝ) (a A : ℝ)
    (hf : HasDerivAt f A a) (he : IsLocalMin f a ∨ IsLocalMax f a) :
    A=0 := by
  rcases he with h|h
  · rw [← hf.deriv]; exact h.deriv_eq_zero
  · rw [← hf.deriv]; exact h.deriv_eq_zero
#print axioms CAL1_P_12_2

#eval IO.println "CHECK CAL1_T_12_3"
theorem CAL1_T_12_3 (f : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (he : f a=f b) : ∃ c∈Ioo a b, deriv f c=0 := by
  exact exists_deriv_eq_zero hab hc he
#print axioms CAL1_T_12_3

#eval IO.println "CHECK CAL1_T_12_4"
theorem CAL1_T_12_4 (f : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c∈Ioo a b, f b-f a=deriv f c*(b-a) := by
  obtain ⟨c,hc',h⟩ := exists_deriv_eq_slope f hab hc hd
  refine ⟨c,hc',?_⟩
  have hn : b-a≠0 := sub_ne_zero.mpr (ne_of_gt hab)
  first | field_simp [hn] at h ⊢; linarith | exact?
#print axioms CAL1_T_12_4

#eval IO.println "CHECK CAL1_T_12_5"
theorem CAL1_T_12_5 (f g : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b)) (hgd : DifferentiableOn ℝ g (Ioo a b)) :
    ∃ c∈Ioo a b, (f b-f a)*deriv g c=(g b-g a)*deriv f c := by
  exact exists_ratio_deriv_eq_ratio_slope g hab hgc hgd f hfc hfd
#print axioms CAL1_T_12_5

-- 12.6: interval Icc formulation follows from the arbitrary-interval
-- result by restricting to each pair of endpoints.
#eval IO.println "CHECK CAL1_C_12_6"
theorem CAL1_C_12_6 (f : ℝ → ℝ) (I : Set ℝ) (hI : OrdConnected I)
    (hc : ContinuousOn f I) (hd : DifferentiableOn ℝ f (interior I)) :
    ((∀ x∈interior I, 0≤deriv f x) → MonotoneOn f I) ∧
    ((∀ x∈interior I, 0<deriv f x) → StrictMonoOn f I) ∧
    ((∀ x∈interior I, deriv f x=0) → ∀ x∈I, ∀ y∈I, f x=f y) := by
  have hcI : Convex ℝ I := hI.convex
  have hmono (g : ℝ → ℝ) (hgc : ContinuousOn g I)
      (hgd : DifferentiableOn ℝ g (interior I))
      (hg : ∀ x∈interior I, 0≤deriv g x) : MonotoneOn g I := by
    first | exact monotoneOn_of_deriv_nonneg hcI hgc hgd hg | exact?
  refine ⟨hmono f hc hd,?_,?_⟩
  · intro h
    exact strictMonoOn_of_deriv_pos hcI hc h
  · intro h x hx y hy
    have h1 := hmono f hc hd (fun z hz => (h z hz).ge)
    have h2 := hmono (-f) hc.neg hd.neg (fun z hz => by
      simp [deriv.neg,h z hz])
    rcases le_total x y with hxy|hyx
    · have hp := h1 hx hy hxy
      have hn := h2 hx hy hxy
      change -f x ≤ -f y at hn
      linarith
    · have hp := h1 hy hx hyx
      have hn := h2 hy hx hyx
      change -f y ≤ -f x at hn
      linarith
#print axioms CAL1_C_12_6

#eval IO.println "CHECK CAL1_C_12_7"
theorem CAL1_C_12_7 (f : ℝ → ℝ) (a b M : ℝ) (hab : a<b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hM : ∀ x∈Ioo a b, |deriv f x|≤M) :
    |f b-f a|≤M*|b-a| := by
  obtain ⟨x,hx,h⟩ := CAL1_T_12_4 f a b hab hc hd
  rw [h,abs_mul]
  exact mul_le_mul_of_nonneg_right (hM x hx) (abs_nonneg _)
#print axioms CAL1_C_12_7

-- CAL1-T-13.2: no continuity of the derivative is assumed.
#eval IO.println "CHECK CAL1_T_13_2"
theorem CAL1_T_13_2 (f : ℝ → ℝ) (I : Set ℝ)
    (hi : OrdConnected I) (ho : IsOpen I) (hd : DifferentiableOn ℝ f I)
    (a b ell : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hell : ell ∈ uIcc (deriv f a) (deriv f b)) :
    ∃ c ∈ Icc a b, deriv f c = ell := by
  have hsub : Icc a b ⊆ I := hi.out ha hb
  have hder : ∀ x∈Icc a b, DifferentiableAt ℝ f x := by
    intro x hx
    exact (hd x (hsub hx)).differentiableAt (ho.mem_nhds (hsub hx))
  have himage : OrdConnected (deriv f '' Icc a b) :=
    (ordConnected_Icc : OrdConnected (Icc a b)).image_deriv hder
  exact himage.uIcc_subset
    (mem_image_of_mem (deriv f) (show a∈Icc a b from ⟨le_rfl,hab.le⟩))
    (mem_image_of_mem (deriv f) (show b∈Icc a b from ⟨hab.le,le_rfl⟩)) hell
#print axioms CAL1_T_13_2

#eval IO.println "CHECK CAL1_C_13_3"
theorem CAL1_C_13_3 (f : ℝ → ℝ) (I : Set ℝ) (hi : OrdConnected I)
    (ho : IsOpen I) (hd : DifferentiableOn ℝ f I) (a L R : ℝ) (ha : a ∈ I)
    (hl : Tendsto (deriv f) (𝓝[Iio a] a) (𝓝 L))
    (hr : Tendsto (deriv f) (𝓝[Ioi a] a) (𝓝 R)) : L = R := by
  by_contra hne
  have hgap : min L R < max L R := by
    rcases lt_or_gt_of_ne hne with h|h
    · simpa [min_eq_left h.le,max_eq_right h.le] using h
    · simpa [min_eq_right h.le,max_eq_left h.le] using h
  obtain ⟨m,hm₁,hm₂⟩ := exists_between hgap
  obtain ⟨k,hk₁,hk₂⟩ := exists_between hm₁
  let ell := if m=deriv f a then k else m
  have he₁ : min L R < ell := by
    dsimp [ell]; split_ifs <;> linarith
  have he₂ : ell < max L R := by
    dsimp [ell]; split_ifs <;> linarith
  have hena : ell≠deriv f a := by
    dsimp [ell]; split_ifs with h
    · linarith
    · exact h
  have heL : ell≠L := by
    rcases le_total L R with h|h
    · rw [min_eq_left h] at he₁; linarith
    · rw [max_eq_left h] at he₂; linarith
  have heR : ell≠R := by
    rcases le_total L R with h|h
    · rw [max_eq_right h] at he₂; linarith
    · rw [min_eq_right h] at he₁; linarith
  obtain ⟨dl,hdl,hl'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl |ell-L|
    (abs_pos.mpr (sub_ne_zero.mpr heL))
  obtain ⟨dr,hdr,hr'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr |ell-R|
    (abs_pos.mpr (sub_ne_zero.mpr heR))
  obtain ⟨d,hdpos,hdI⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  let r := min (min dl dr) d / 2
  have hrpos : 0<r := div_pos (lt_min (lt_min hdl hdr) hdpos) (by norm_num)
  have hrl : r<dl := by
    have := min_le_left (min dl dr) d
    have := min_le_left dl dr
    dsimp [r]; linarith
  have hrr : r<dr := by
    have := min_le_left (min dl dr) d
    have := min_le_right dl dr
    dsimp [r]; linarith
  have hrd : r<d := by
    have := min_le_right (min dl dr) d
    dsimp [r]; linarith
  have hdist (x : ℝ) (hx : x∈Icc (a-r) (a+r)) : dist x a ≤ r := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hmem (x : ℝ) (hx : x∈Icc (a-r) (a+r)) : x∈I :=
    hdI (show x∈Metric.ball a d from (hdist x hx).trans_lt hrd)
  have hleft (x : ℝ) (hx : x∈Icc (a-r) (a+r)) (hxa : x<a) :
      |deriv f x-L| < |ell-L| := by
    simpa only [Real.dist_eq] using hl' (show x∈Iio a from hxa) ((hdist x hx).trans_lt hrl)
  have hright (x : ℝ) (hx : x∈Icc (a-r) (a+r)) (hxa : a<x) :
      |deriv f x-R| < |ell-R| := by
    simpa only [Real.dist_eq] using hr' (show x∈Ioi a from hxa) ((hdist x hx).trans_lt hrr)
  have hxl : a-r∈Icc (a-r) (a+r) := ⟨le_rfl,by linarith⟩
  have hxr : a+r∈Icc (a-r) (a+r) := ⟨by linarith,le_rfl⟩
  have hell : ell∈uIcc (deriv f (a-r)) (deriv f (a+r)) := by
    have h₁ := hleft _ hxl (by linarith)
    have h₂ := hright _ hxr (by linarith)
    rcases lt_or_gt_of_ne hne with h|h
    · rw [min_eq_left h.le] at he₁
      rw [max_eq_right h.le] at he₂
      rw [abs_of_pos (sub_pos.mpr he₁),abs_lt] at h₁
      rw [abs_of_neg (sub_neg.mpr he₂),abs_lt] at h₂
      rw [uIcc_of_le (by linarith [h₁.2,h₂.1])]
      exact ⟨by linarith [h₁.2],by linarith [h₂.1]⟩
    · rw [min_eq_right h.le] at he₁
      rw [max_eq_left h.le] at he₂
      rw [abs_of_neg (sub_neg.mpr he₂),abs_lt] at h₁
      rw [abs_of_pos (sub_pos.mpr he₁),abs_lt] at h₂
      rw [uIcc_of_ge (by linarith [h₁.1,h₂.2])]
      exact ⟨by linarith [h₂.2],by linarith [h₁.1]⟩
  obtain ⟨c,hc,hce⟩ := CAL1_T_13_2 f I hi ho hd (a-r) (a+r) ell
    (hmem _ hxl) (hmem _ hxr) (by linarith) hell
  rcases lt_trichotomy c a with h|h|h
  · have hh := hleft c hc h
    rw [hce] at hh
    exact (lt_irrefl _) hh
  · subst c
    exact hena hce.symm
  · have hh := hright c hc h
    rw [hce] at hh
    exact (lt_irrefl _) hh
#print axioms CAL1_C_13_3

#eval IO.println "CHECK CAL1_T_13_4"
theorem CAL1_T_13_4 (f g : ℝ → ℝ) (a L δ : ℝ) (hδ : 0 < δ)
    (hfc : ContinuousOn f (Ioo (a-δ) (a+δ)))
    (hgc : ContinuousOn g (Ioo (a-δ) (a+δ)))
    (hf0 : f a = 0) (hg0 : g a = 0)
    (hfd : ∀ x ∈ Ioo (a-δ) (a+δ), x ≠ a → DifferentiableAt ℝ f x)
    (hgd : ∀ x ∈ Ioo (a-δ) (a+δ), x ≠ a → DifferentiableAt ℝ g x)
    (hgn : ∀ x ∈ Ioo (a-δ) (a+δ), x ≠ a → deriv g x ≠ 0)
    (hlim : Tendsto (fun x => deriv f x / deriv g x) (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 L) := by
  have ha : a ∈ Ioo (a-δ) (a+δ) := ⟨by linarith,by linarith⟩
  have hn : Ioo (a-δ) (a+δ) ∈ 𝓝[≠] a :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha)
  have hp : ({a}ᶜ : Set ℝ) ∈ 𝓝[≠] a := self_mem_nhdsWithin
  have hff : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (deriv f x) x := by
    filter_upwards [hn,hp] with x hx hxa
    exact (hfd x hx (by simpa using hxa)).hasDerivAt
  have hgg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (deriv g x) x := by
    filter_upwards [hn,hp] with x hx hxa
    exact (hgd x hx (by simpa using hxa)).hasDerivAt
  have hnon : ∀ᶠ x in 𝓝[≠] a, deriv g x ≠ 0 := by
    filter_upwards [hn,hp] with x hx hxa
    exact hgn x hx (by simpa using hxa)
  have hfl : Tendsto f (𝓝[≠] a) (𝓝 0) := by
    rw [← hf0]
    exact ((hfc a ha).continuousAt (isOpen_Ioo.mem_nhds ha)).tendsto.mono_left nhdsWithin_le_nhds
  have hgl : Tendsto g (𝓝[≠] a) (𝓝 0) := by
    rw [← hg0]
    exact ((hgc a ha).continuousAt (isOpen_Ioo.mem_nhds ha)).tendsto.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsNE hff hgg hnon hfl hgl hlim
#print axioms CAL1_T_13_4

noncomputable def TaylorPolynomial (f : ℝ → ℝ) (a x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), iteratedDeriv k f a / (k.factorial : ℝ) * (x-a)^k

-- CAL1-T-14.2: C^n plus existence of derivative n+1, not C^(n+1).
#eval IO.println "CHECK CAL1_T_14_2"
theorem CAL1_T_14_2 (f : ℝ → ℝ) (I : Set ℝ) (a x : ℝ) (n : ℕ)
    (hi : OrdConnected I) (ho : IsOpen I) (ha : a ∈ I) (hx : x ∈ I)
    (hne : x ≠ a) (hc : ContDiffOn ℝ n f I)
    (hd : ∀ t ∈ I, DifferentiableAt ℝ (iteratedDeriv n f) t) :
    ∃ ξ ∈ Ioo (min a x) (max a x),
      f x = TaylorPolynomial f a x n +
        iteratedDeriv (n+1) f ξ / ((n+1).factorial : ℝ) * (x-a)^(n+1) := by
  let J := uIcc a x
  let K := uIoo a x
  have hJI : J ⊆ I := hi.uIcc_subset ha hx
  have hKJ : K ⊆ J := by
    intro t ht
    exact ⟨ht.1.le,ht.2.le⟩
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_uIcc (Ne.symm hne)
  have heq (k : ℕ) (hk : k≤n) (t : ℝ) (ht : t∈J) :
      iteratedDerivWithin k f J t = iteratedDeriv k f t := by
    have hct : ContDiffAt ℝ n f t := (hc t (hJI ht)).contDiffAt (ho.mem_nhds (hJI ht))
    exact iteratedDerivWithin_eq_iteratedDeriv hu (hct.of_le (by exact_mod_cast hk)) ht
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin n f J) K := by
    intro t ht
    apply (hd t (hJI (hKJ ht))).differentiableWithinAt.congr
    · intro y hy
      exact heq n le_rfl y (hKJ hy)
    · exact heq n le_rfl t (hKJ ht)
  obtain ⟨ξ,hξ,hTaylor⟩ := taylor_mean_remainder_lagrange (Ne.symm hne) (hc.mono hJI) hdiff
  have hJnhds : J∈𝓝 ξ := mem_of_superset (isOpen_Ioo.mem_nhds hξ) hKJ
  have hnext : iteratedDerivWithin (n+1) f J ξ = iteratedDeriv (n+1) f ξ := by
    rw [iteratedDerivWithin_succ,iteratedDeriv_succ]
    rw [derivWithin_congr (fun y hy => heq n le_rfl y hy) (heq n le_rfl ξ (hKJ hξ))]
    exact derivWithin_of_mem_nhds hJnhds
  have hpoly : taylorWithinEval f n J a x = TaylorPolynomial f a x n := by
    rw [taylor_within_apply,TaylorPolynomial]
    apply Finset.sum_congr rfl
    intro k hk
    rw [heq k (by have := Finset.mem_range.mp hk; omega) a (show a∈J from left_mem_uIcc)]
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring
  change f x - taylorWithinEval f n J a x =
    iteratedDerivWithin (n+1) f J ξ * (x-a)^(n+1) / ((n+1).factorial:ℝ) at hTaylor
  rw [hpoly,hnext] at hTaylor
  refine ⟨ξ,hξ,?_⟩
  rw [div_eq_mul_inv] at hTaylor ⊢
  linarith [show iteratedDeriv (n+1) f ξ * (x-a)^(n+1) * ((n+1).factorial:ℝ)⁻¹ =
    iteratedDeriv (n+1) f ξ * ((n+1).factorial:ℝ)⁻¹ * (x-a)^(n+1) by ring]
#print axioms CAL1_T_14_2

theorem TaylorErrorAlgebra (f T : ℝ → ℝ) (a x ξ M : ℝ) (n : ℕ)
    (h : f x=T x+iteratedDeriv (n+1) f ξ / ((n+1).factorial:ℝ)*(x-a)^(n+1))
    (hb : |iteratedDeriv (n+1) f ξ|≤M) :
    |f x-T x|≤M/((n+1).factorial:ℝ)*|x-a|^(n+1) := by
  have hfac : 0 < ((n+1).factorial:ℝ) := by positivity
  rw [h,add_sub_cancel_left,abs_mul,abs_div,abs_of_pos hfac,abs_pow]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hfac.le) (by positivity)
#eval IO.println "CHECK CAL1_C_14_3"
theorem CAL1_C_14_3 (f : ℝ → ℝ) (I : Set ℝ) (a x M : ℝ) (n : ℕ)
    (hi : OrdConnected I) (ho : IsOpen I) (ha : a ∈ I) (hx : x ∈ I)
    (hne : x ≠ a) (hc : ContDiffOn ℝ n f I)
    (hd : ∀ t ∈ I, DifferentiableAt ℝ (iteratedDeriv n f) t)
    (hb : ∀ t ∈ Ioo (min a x) (max a x), |iteratedDeriv (n+1) f t| ≤ M) :
    |f x-TaylorPolynomial f a x n| ≤ M/((n+1).factorial:ℝ)*|x-a|^(n+1) := by
  obtain ⟨ξ,hξ,heq⟩ := CAL1_T_14_2 f I a x n hi ho ha hx hne hc hd
  exact TaylorErrorAlgebra f (fun t => TaylorPolynomial f a t n) a x ξ M n heq (hb ξ hξ)
#print axioms CAL1_C_14_3

-- CAL1-C-14.5: strict local minimum / maximum.
-- The C^2 hypotheses imply the local derivative facts used below.
theorem C2Facts (f : ℝ → ℝ) (I : Set ℝ) (ho : IsOpen I)
    (hc : ContDiffOn ℝ 2 f I) :
    ContinuousOn (deriv f) I ∧ ContinuousOn (iteratedDeriv 2 f) I ∧
      (∀ t∈I, DifferentiableAt ℝ (iteratedDeriv 1 f) t) := by
  have h1 : ContinuousOn (iteratedDeriv 1 f) I :=
    (hc.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) ho.uniqueDiffOn).congr
      (fun t ht => (iteratedDerivWithin_of_isOpen ho ht).symm)
  have h2 : ContinuousOn (iteratedDeriv 2 f) I :=
    (hc.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) ho.uniqueDiffOn).congr
      (fun t ht => (iteratedDerivWithin_of_isOpen ho ht).symm)
  have h3 : DifferentiableOn ℝ (iteratedDeriv 1 f) I :=
    (hc.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) ho.uniqueDiffOn).congr
      (fun t ht => (iteratedDerivWithin_of_isOpen ho ht).symm)
  exact ⟨by simpa only [iteratedDeriv_one] using h1,h2,
    fun t ht => (h3 t ht).differentiableAt (ho.mem_nhds ht)⟩

theorem TaylorOne (f : ℝ → ℝ) (I : Set ℝ) (hi : OrdConnected I) (ho : IsOpen I)
    (hc : ContDiffOn ℝ 2 f I) (a x : ℝ) (ha : a∈I) (hx : x∈I) (hne : x≠a) :
    ∃ t∈Ioo (min a x) (max a x),
      f x=f a+deriv f a*(x-a)+iteratedDeriv 2 f t/2*(x-a)^2 := by
  obtain ⟨t,ht,he⟩ := CAL1_T_14_2 f I a x 1 hi ho ha hx hne
    (hc.of_le (by norm_num)) (C2Facts f I ho hc).2.2
  refine ⟨t,ht,?_⟩
  norm_num [TaylorPolynomial,Finset.sum_range_succ,iteratedDeriv_one] at he
  linarith

#eval IO.println "CHECK CAL1_C_14_5"
theorem CAL1_C_14_5 (f : ℝ → ℝ) (a : ℝ) (I : Set ℝ)
    (hi : OrdConnected I) (ho : IsOpen I) (ha : a ∈ I)
    (hc : ContDiffOn ℝ 2 f I) (hzero : deriv f a = 0) :
    (0 < iteratedDeriv 2 f a →
      ∃ r > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < r → f a < f x) ∧
    (iteratedDeriv 2 f a < 0 →
      ∃ r > 0, ∀ x : ℝ, 0 < |x-a| → |x-a| < r → f x < f a) := by
  have hca : ContinuousAt (iteratedDeriv 2 f) a :=
    ((C2Facts f I ho hc).2.1 a ha).continuousAt (ho.mem_nhds ha)
  obtain ⟨d,hd,hI⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  have aux (r x t : ℝ) (hr : 0 < r) (hx : |x-a| < r)
      (ht : t∈Ioo (min a x) (max a x)) : |t-a| < r := by
    rw [abs_lt] at hx ⊢
    rcases le_total a x with h|h
    · rw [min_eq_left h,max_eq_right h] at ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · rw [min_eq_right h,max_eq_left h] at ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  constructor
  · intro hp
    obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hca (iteratedDeriv 2 f a) hp
    refine ⟨min d δ,lt_min hd hδ,?_⟩
    intro x hxn hx
    have hxd : |x-a| < d := hx.trans_le (min_le_left _ _)
    have hxI : x∈I := hI (by simpa [Metric.mem_ball,Real.dist_eq] using hxd)
    have hne : x ≠ a := sub_ne_zero.mp (abs_pos.mp hxn)
    obtain ⟨t,ht,he⟩ := TaylorOne f I hi ho hc a x ha hxI hne
    have htd := aux δ x t hδ (hx.trans_le (min_le_right _ _)) ht
    have h := hh (by simpa [Real.dist_eq] using htd)
    rw [Real.dist_eq,abs_lt] at h
    have hpos : 0 < iteratedDeriv 2 f t := by linarith [h.1]
    rw [he,hzero,zero_mul,add_zero]
    have hprod := mul_pos (div_pos hpos (by norm_num : (0:ℝ) < 2))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · intro hp
    obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hca (-iteratedDeriv 2 f a) (by linarith)
    refine ⟨min d δ,lt_min hd hδ,?_⟩
    intro x hxn hx
    have hxd : |x-a| < d := hx.trans_le (min_le_left _ _)
    have hxI : x∈I := hI (by simpa [Metric.mem_ball,Real.dist_eq] using hxd)
    have hne : x ≠ a := sub_ne_zero.mp (abs_pos.mp hxn)
    obtain ⟨t,ht,he⟩ := TaylorOne f I hi ho hc a x ha hxI hne
    have htd := aux δ x t hδ (hx.trans_le (min_le_right _ _)) ht
    have h := hh (by simpa [Real.dist_eq] using htd)
    rw [Real.dist_eq,abs_lt] at h
    have hneg : iteratedDeriv 2 f t < 0 := by linarith [h.2]
    rw [he,hzero,zero_mul,add_zero]
    have hprod := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg (by norm_num : (0:ℝ) < 2))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
#print axioms CAL1_C_14_5

noncomputable def NewtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / deriv f x

noncomputable def NewtonSequence (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  Nat.rec x₀ (fun _ x => NewtonStep f x)

-- CAL1-T-15.2: nonzero denominators explicitly required, since Lean
-- division is totalized. Convergence alone does not imply definedness.
#eval IO.println "CHECK CAL1_T_15_2"
theorem CAL1_T_15_2 (f : ℝ → ℝ) (α : ℝ) (I : Set ℝ)
    (hi : OrdConnected I) (ho : IsOpen I) (hα : α ∈ I)
    (hc : ContDiffOn ℝ 2 f I) (hf : f α = 0) (hd : deriv f α ≠ 0) :
    ∃ r > 0, ∃ C > 0, ∀ x₀ : ℝ, |x₀-α| ≤ r →
      (∀ n, NewtonSequence f x₀ n ∈ I ∧ deriv f (NewtonSequence f x₀ n) ≠ 0) ∧
      Lim (NewtonSequence f x₀) α ∧
      (∀ n, |NewtonSequence f x₀ (n+1)-α| ≤ 
        C * |NewtonSequence f x₀ n-α|^2) := by
  have hcont1 : ContinuousAt (deriv f) α :=
    ((C2Facts f I ho hc).1 α hα).continuousAt (ho.mem_nhds hα)
  have hcont2 : ContinuousAt (iteratedDeriv 2 f) α :=
    ((C2Facts f I ho hc).2.1 α hα).continuousAt (ho.mem_nhds hα)
  let m := |deriv f α|/2
  let M := |iteratedDeriv 2 f α|+1
  have hm : 0 < m := div_pos (abs_pos.mpr hd) (by norm_num)
  have hM : 0 < M := by dsimp [M]; linarith [abs_nonneg (iteratedDeriv 2 f α)]
  obtain ⟨d,hdpos,hI⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hα)
  obtain ⟨d1,hd1,h1⟩ := Metric.continuousAt_iff.mp hcont1 m hm
  obtain ⟨d2,hd2,h2⟩ := Metric.continuousAt_iff.mp hcont2 1 zero_lt_one
  let C := M/(2 * m)
  have hC : 0 < C := div_pos hM (by positivity)
  let r := min (min d (min d1 d2)/2) (1/(2 * C))
  have hr : 0 < r := lt_min (div_pos (lt_min hdpos (lt_min hd1 hd2)) (by norm_num))
    (div_pos zero_lt_one (by positivity))
  have hrd : r < d := by
    have h := min_le_left (min d (min d1 d2)/2) (1/(2 * C))
    have h' := min_le_left d (min d1 d2)
    dsimp [r]; linarith
  have hrd1 : r < d1 := by
    have h := min_le_left (min d (min d1 d2)/2) (1/(2 * C))
    have h' := min_le_right d (min d1 d2)
    have h'' := min_le_left d1 d2
    dsimp [r]; linarith
  have hrd2 : r < d2 := by
    have h := min_le_left (min d (min d1 d2)/2) (1/(2 * C))
    have h' := min_le_right d (min d1 d2)
    have h'' := min_le_right d1 d2
    dsimp [r]; linarith
  have hCr : C * r ≤ 1/2 := by
    have h : r ≤ 1/(2 * C) := min_le_right _ _
    have h' := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp h
    linarith
  have hlocal (x : ℝ) (hx : |x-α| ≤ r) : x∈I ∧ m ≤ |deriv f x| ∧
      |iteratedDeriv 2 f x| ≤ M := by
    have hxI : x∈I := hI (by
      rw [Metric.mem_ball,Real.dist_eq]
      exact hx.trans_lt hrd)
    have h := h1 (show dist x α < d1 by rw [Real.dist_eq]; exact hx.trans_lt hrd1)
    have h' := h2 (show dist x α < d2 by rw [Real.dist_eq]; exact hx.trans_lt hrd2)
    rw [Real.dist_eq] at h h'
    have ht := abs_add_le (deriv f α-deriv f x) (deriv f x)
    rw [sub_add_cancel,abs_sub_comm (deriv f α) (deriv f x)] at ht
    have ht' := abs_add_le (iteratedDeriv 2 f x-iteratedDeriv 2 f α) (iteratedDeriv 2 f α)
    rw [sub_add_cancel] at ht'
    exact ⟨hxI,by dsimp [m] at * ; linarith,by dsimp [M]; linarith⟩
  have hstep (x : ℝ) (hx : |x-α| ≤ r) :
      |NewtonStep f x-α| ≤ C * |x-α|^2 := by
    have hxI := (hlocal x hx).1
    have hn : deriv f x ≠ 0 := by
      intro hz
      have hh := (hlocal x hx).2.1
      rw [hz,abs_zero] at hh
      linarith
    by_cases he : x=α
    · subst x
      simp [NewtonStep,hf]
    obtain ⟨t,ht,htay⟩ := TaylorOne f I hi ho hc x α hxI hα (Ne.symm he)
    have htbound : |t-α| ≤ r := by
      rw [abs_le] at hx ⊢
      rcases le_total x α with hh|hh
      · rw [min_eq_left hh,max_eq_right hh] at ht
        exact ⟨by linarith [ht.1,hx.1],by linarith [ht.2]⟩
      · rw [min_eq_right hh,max_eq_left hh] at ht
        exact ⟨by linarith [ht.1],by linarith [ht.2,hx.2]⟩
    have htM := (hlocal t htbound).2.2
    have heq : NewtonStep f x-α = iteratedDeriv 2 f t * (x-α)^2/(2 * deriv f x) := by
      unfold NewtonStep
      field_simp [hn]
      rw [hf] at htay
      nlinarith [htay]
    rw [heq,abs_div,abs_mul,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hden : 0 < 2 * |deriv f x| := mul_pos (by norm_num) (abs_pos.mpr hn)
    have hden' : 2 * m ≤ 2 * |deriv f x| := by linarith [(hlocal x hx).2.1]
    calc
      |iteratedDeriv 2 f t| * |x-α|^2/(2 * |deriv f x|) ≤ 
          M * |x-α|^2/(2 * |deriv f x|) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htM (sq_nonneg _)) hden.le
      _ ≤ M * |x-α|^2/(2 * m) :=
        div_le_div_of_nonneg_left (mul_nonneg hM.le (sq_nonneg _)) (by positivity) hden'
      _ = C * |x-α|^2 := by dsimp [C]; ring
  refine ⟨r,hr,C,hC,?_⟩
  intro x₀ hx₀
  let x := NewtonSequence f x₀
  let e (n : ℕ) := |x n-α|
  have hen (n : ℕ) : 0 ≤ e n := abs_nonneg _
  have hxstep (n : ℕ) : x (n+1)=NewtonStep f (x n) := rfl
  have hhalf (n : ℕ) (hn : e n ≤ r) : e (n+1) ≤ e n/2 := by
    have hq : e (n+1) ≤ C * (e n)^2 := by
      change |x (n+1)-α| ≤ C * |x n-α|^2
      rw [hxstep]
      exact hstep _ hn
    have hce : C * e n ≤ 1/2 := (mul_le_mul_of_nonneg_left hn hC.le).trans hCr
    have hmul := mul_le_mul_of_nonneg_right hce (hen n)
    nlinarith [hq,hmul]
  have her (n : ℕ) : e n ≤ r := by
    induction n with
    | zero => exact hx₀
    | succ n ih => linarith [hhalf n ih]
  have hgeom (n : ℕ) : e n * ((n:ℝ)+1) ≤ e 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hhalf n (her n)
      have hn : 0 ≤ (n:ℝ) := by positivity
      have hp := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)+2 by linarith)
      have hp' := mul_nonneg (hen n) hn
      push_cast
      nlinarith
  refine ⟨?_,?_,?_⟩
  · intro n
    have h := hlocal (x n) (her n)
    refine ⟨h.1,?_⟩
    intro hz
    have hh := h.2.1
    rw [hz,abs_zero] at hh
    linarith
  · apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (e 0/ε)
    refine ⟨N,?_⟩
    intro n hn
    have hNr : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hnε : e 0 < ε * ((n:ℝ)+1) := by
      have h := (div_lt_iff₀ he).mp hN
      have hp := mul_le_mul_of_nonneg_right hNr he.le
      nlinarith
    have hlt : e n < ε := by
      by_contra! h
      have hp := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)+1 by positivity)
      linarith [hgeom n]
    simpa [Real.dist_eq,e,x] using hlt
  · intro n
    change |x (n+1)-α| ≤ C * |x n-α|^2
    rw [hxstep]
    exact hstep _ (her n)
#print axioms CAL1_T_15_2

#eval IO.println "CHECK CAL1_P_15_6"
theorem CAL1_P_15_6 (e : ℕ → ℝ) (C : ℝ) (hc : 0<C)
    (he : ∀ n, 0≤e n) (hstep : ∀ n, e (n+1) ≤ C*(e n)^2)
    (hsmall : C*e 0<1) :
    ∀ n, e n ≤ (C*e 0)^(2^n)/C := by
  have h (n : ℕ) : C*e n ≤ (C*e 0)^(2^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnn : 0≤C*e n := mul_nonneg hc.le (he n)
      have hbase : 0 ≤ (C*e 0)^(2^n) := pow_nonneg (mul_nonneg hc.le (he 0)) _
      have hsq : (C*e n)^2 ≤ ((C*e 0)^(2^n))^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ih) (add_nonneg hnn hbase)]
      calc
        C*e (n+1) ≤ C*(C*(e n)^2) := mul_le_mul_of_nonneg_left (hstep n) hc.le
        _ = (C*e n)^2 := by ring
        _ ≤ _ := hsq
        _ = (C*e 0)^(2^(n+1)) := by rw [← pow_mul,pow_succ]
  intro n
  exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using h n)
#print axioms CAL1_P_15_6

#eval IO.println "END CAL1-007"
end Tokuron.CAL1
