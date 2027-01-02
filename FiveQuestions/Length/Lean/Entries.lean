module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Restart times, analytic radii, and entries into the high-count set. -/
public noncomputable section
open Set
namespace FiveQuestions.Entries

theorem window {q P angle : ℝ} (hq : 0 < q) :
    q + P^2/q - 2*angle = 2*(P-angle) + (q-P)^2/q := by
  field_simp
  ring

theorem distant_scales {q P angle : ℝ} (hq : 0 < q) (ha : 0 ≤ angle)
    (h : 2*q ≤ P ∨ 2*P ≤ q) :
    (P-angle)/2 ≤ (q-P)^2/q := by
  rw [le_div_iff₀ hq]
  have ht := mul_nonneg ha hq.le
  rcases h with h|h
  · nlinarith only [ht, mul_nonneg (show 0 ≤ P-2*q by linarith)
        (show 0 ≤ 2*P-q by linarith)]
  · nlinarith only [ht, mul_nonneg (show 0 ≤ q-2*P by linarith)
        (show 0 ≤ 2*q-P by linarith)]

/-- The flux is differentiated at fixed arclength from a moving origin.
The last derivative accounts for motion of the arclength coordinate. -/
theorem local_flux {U p F g V : ℝ → ℝ} {y a b l : ℝ}
    (hu : HasDerivAt U (p y) y) (hp : HasDerivAt p a y)
    (hf : HasDerivAt F (g y) y) (hg : HasDerivAt g b y)
    (hv : HasDerivAt V (U y * F y-l) y)
    (he : 2*a + U y^3 = F y) :
    HasDerivAt (fun x => 2*p x*F x - 2*U x*g x - V x*(U x*U x))
      (2*U y*(-b-U y*(U y*F y-l)-V y*p y) - l*U y^2+F y^2) y := by
  have h := (((hp.const_mul 2).mul hf).sub
    ((hu.const_mul 2).mul hg)).sub (hv.mul (hu.mul hu))
  convert h using 1 <;> first | rfl | (simp only [Pi.mul_apply]; rw [← he]; ring)

/-- Scaling the two errors separately avoids a maximal function in time. -/
theorem weighted_loss {r u f d e : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1)
    (hd : u^2 ≤ 2*(d+1)) (he : (f-u)^2 = e) :
    (r*u)^2+(r^3*f)^2 ≤ 6*r^2*(d+1+r^4*e) := by
  have h1 : (r^3*f)^2 ≤ 2*r^6*e + 2*r^6*u^2 := by
    rw [← he]
    nlinarith only [sq_nonneg (r^3*(f-2*u))]
  have h2 := mul_le_mul_of_nonneg_right
    (show r^6 ≤ r^2 by
      simpa using pow_le_pow_of_le_one hr hs (show 2 ≤ 6 by decide)) (sq_nonneg u)
  have h3 : 0 ≤ e := he ▸ sq_nonneg _
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hd (sq_nonneg r),
    mul_nonneg (show 0 ≤ r^6 by positivity) h3]

theorem bad_centers {r d m B : ℝ} (hr : 0 < r)
    (h : m*(d*r^3) ≤ 10*r*(2*B*r^4)) :
    m*d ≤ 20*B*r^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < r^3 by positivity)
  linarith only [h]

/-- There is no loss of control from arbitrarily many nested cutoffs.
Use the normalized quantities x i = (1+M i) / 16^i. -/
theorem nested {x : ℕ → ℝ} {C M : ℝ} (hc : 0 < C)
    (hm : ∀ i, x i ≤ M) (hs : ∀ i, x i^2 ≤ C*x (i+1)) :
    x 0 ≤ C := by
  by_contra! h
  have hx (i : ℕ) : C + 2^i*(x 0-C) ≤ x i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ha : C*(2*x i-C) ≤ C*x (i+1) := by
        nlinarith only [hs i,sq_nonneg (x i-C)]
      rw [pow_succ]
      linarith only [ih,le_of_mul_le_mul_left ha hc]
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt ((M-C)/(x 0-C))
    (by norm_num : (1:ℝ) < 2)
  linarith only [hx i,hm i,(div_lt_iff₀ (sub_pos.mpr h)).mp hi]

/-- Sum over disjoint arcs of lengths at least x^3. The number of
zeros on an enlarged arc is at most A*x^4. -/
theorem pack {ι : Type*} (s : Finset ι) {x length zeros : ι → ℝ}
    {A L : ℝ} (ha : 0 ≤ A) (hl : 0 ≤ L)
    (h : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ L ∧ x i^3 ≤ length i ∧ zeros i ≤ A*x i^4)
    (hb : ∑ i ∈ s, length i ≤ L^3) :
    ∑ i ∈ s, zeros i ≤ A*L^4 := by
  calc
    _ ≤ ∑ i ∈ s, A*L*length i := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hp,hx,hr,hz⟩ := h i hi
      rw [pow_succ] at hz
      linarith only [hz,mul_le_mul_of_nonneg_left (mul_le_mul hr hx hp
        ((show 0 ≤ x i^3 by positivity).trans hr)) ha]
    _ ≤ A*L^4 := by
      rw [← Finset.mul_sum,pow_succ L]
      linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg ha hl)]

theorem moments {B J h : ℝ}
    (hd : h^3 ≤ B^4*J^2) : h^9 ≤ B^12*(J^3)^2 := by
  have he := pow_le_pow_left₀ (show 0 ≤ max 0 (h^3) from le_max_left _ _)
    (max_le (show 0 ≤ B^4*J^2 by positivity) hd) 3
  by_cases hh : 0 ≤ h
  · rw [max_eq_right (show 0 ≤ h^3 by positivity)] at he
    linarith only [he]
  · have hn : h ≤ 0 := (lt_of_not_ge hh).le
    exact (show h^9 ≤ 0 from by
      linarith only [mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ h^8 by positivity)]).trans
      (by positivity)

/-- The entry can be found even if there are infinitely many switches. -/
theorem last {a b : ℝ} {s : Set ℝ} (h : IsClosed s)
    (hab : a ≤ b) (ha : a ∈ s) (hb : b ∉ s) :
    ∃ u ∈ Ico a b, u ∈ s ∧ ∀ v ∈ Ioc u b, v ∉ s := by
  obtain ⟨u,hu,hm⟩ := (isCompact_Icc.inter_right h).exists_isGreatest
    (show (Icc a b ∩ s).Nonempty from ⟨a,⟨le_rfl,hab⟩,ha⟩)
  refine ⟨u,⟨hu.1.1,lt_of_le_of_ne hu.1.2 (fun e => hb (e ▸ hu.2))⟩,hu.2,?_⟩
  intro v hv hs
  exact hv.1.not_ge (hm (show v ∈ Icc a b ∩ s from
    ⟨⟨hu.1.1.trans hv.1.le,hv.2⟩,hs⟩))

theorem reach {a t : ℝ} {F : ℝ → ℝ} (hf : Continuous F)
    (hd : ∀ s ≥ a, s < F s) (ht : F a ≤ t) :
    ∃ s ≥ a, F s = t := by
  have h := (hd a le_rfl).le.trans ht
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc h hf.continuousOn
    (show t ∈ Icc (F a) (F t) from ⟨ht,(hd t h).le⟩)
  exact ⟨s,hs.1,he⟩

/-- F is the end of the interval restarted from the current curve.
Extend the data constantly before the initial time a. The input inequalities
are the local analytic estimate, propagation at small initial defect and
the low-count differential inequality integrated on one interval. -/
theorem forced_entry {W Z F : ℝ → ℝ} {a K B D E G : ℝ}
    (hw : Continuous W) (hf : Continuous F) (hd : ∀ s ≥ a, s < F s)
    (hz : IsClosed {s | Z s ≤ K})
    (h0 : Z a ≤ K) (h1 : W a ≤ D) (h2 : D ≤ E)
    (hsmall : ∀ s ≥ a, W s ≤ B →
      (∃ v ∈ Ioc s (F s), Z v ≤ K) ∧ ∀ t ∈ Icc s (F s), W t ≤ D)
    (hlow : ∀ s t, a ≤ s → s < t → W s ≤ D →
      (∀ u ∈ Ioc s t, Z u ≤ K) → W t ≤ E)
    (hend : ∀ s ≥ a, W s ≤ E → Z (F s) ≤ G)
    (hu : ∃ t ≥ F a, G < Z t) :
    ∃ s ≥ a, Z s ≤ K ∧ B < W s ∧ ∃ b > s, ∀ u ∈ Ioc s b, K < Z u := by
  obtain ⟨t,ht,hzt⟩ := hu
  obtain ⟨v,hv,rfl⟩ := reach hf hd ht
  have hbig : E < W v := lt_of_not_ge (fun h => hzt.not_ge (hend v hv h))
  obtain ⟨w,hwv,hwD,ha⟩ := last (isClosed_le hw continuous_const) hv h1
    (show ¬ W v ≤ D from (h2.trans_lt hbig).not_ge)
  have he : ¬ ∀ u ∈ Ioc w v, Z u ≤ K := by
    intro hh
    exact hbig.not_ge (hlow w v hwv.1 hwv.2 hwD hh)
  push Not at he
  obtain ⟨u,hu,hzu⟩ := he
  obtain ⟨s,hs,hsk,hg⟩ := last hz (hwv.1.trans hu.1.le) h0
    (show ¬ Z u ≤ K from hzu.not_ge)
  have hh (r : ℝ) (hr : r ∈ Ioc s u) : K < Z r := lt_of_not_ge (hg r hr)
  refine ⟨s,hs.1,hsk,?_,u,hs.2,hh⟩
  by_contra! h
  obtain ⟨⟨p,hp,hZ⟩,hW⟩ := hsmall s hs.1 h
  have hut : u < F s := lt_of_not_ge fun hle =>
    (hh p ⟨hp.1,hp.2.trans hle⟩).not_ge hZ
  exact ha u hu (hW u ⟨hs.2.le,hut.le⟩)

/-- b is the sixteenth root of the tested threshold. -/
theorem power_price {b C c W z : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hsmall : C*(2*c)^16 < 1) (hb9 : 1 ≤ c*b^9)
    (hw : 0 ≤ W) (hw' : W ≤ c*b^9)
    (hz : z^9 ≤ C*(1+W)^16) : z < b^16 := by
  by_contra! he
  have hp := pow_le_pow_left₀ (show 0 ≤ b^16 by positivity) he 9
  have h1 := pow_le_pow_left₀ (show 0 ≤ 1+W by positivity)
    (show 1+W ≤ (2*c)*b^9 by linarith) 16
  rw [mul_pow] at h1
  linarith only [hp,hz,mul_le_mul_of_nonneg_left h1 hC,
    mul_lt_mul_of_pos_right hsmall (show 0 < (b^9)^16 by positivity)]

theorem energy_price {b c W P : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : c*b^9 ≤ W) (hp : W ≤ P) : c^2*b^18 ≤ P^2 := by
  linarith only [pow_le_pow_left₀ (show 0 ≤ c*b^9 by positivity) (hw.trans hp) 2]

/-- From the two smoothing estimates and the two interval estimates to a
threshold entry with a specified lower bound on geometric energy. -/
theorem energy_event {W Z F P : ℝ → ℝ} {a b C c : ℝ}
    (hw : Continuous W) (hf : Continuous F) (hd : ∀ s ≥ a, s < F s)
    (hp : ∀ s ≥ a, 0 ≤ W s ∧ W s ≤ P s)
    (hb : 0 < b) (hc : 0 < c) (hC : 0 ≤ C)
    (hsmall : C*(2*c)^16 < 1) (hb9 : 1 ≤ c*b^9)
    (hz : IsClosed {s | Z s ≤ b^16}) (h0 : Z a ≤ b^16)
    (hmean : ∀ s ≥ a, ∃ v ∈ Ioc s (F s), Z v^9 ≤ C*(1+W s)^16)
    (hprop : ∀ s ≥ a, ∀ t ∈ Icc s (F s), W t ≤ C*W s)
    (hlow : ∀ s t, a ≤ s → s < t →
      (∀ u ∈ Ioc s t, Z u ≤ b^16) → W t ≤ C*(W s+b^24))
    (hend : ∀ s ≥ a, Z (F s)^3 ≤ C*(1+W s)^8)
    (hu : ∀ G, ∃ t ≥ F a, G < Z t) :
    ∃ s ≥ a, Z s ≤ b^16 ∧ c*b^9 < W s ∧ c^2*b^18 ≤ P s^2 ∧
      ∃ d > s, ∀ u ∈ Ioc s d, b^16 < Z u := by
  let D := max (W a) (C*(c*b^9))
  let E := max D (C*(D+b^24))
  let G := 1+C*(1+E)^8
  have hh : ∀ s ≥ a, W s ≤ c*b^9 →
      (∃ v ∈ Ioc s (F s), Z v ≤ b^16) ∧ ∀ t ∈ Icc s (F s), W t ≤ D := by
    intro s hs hws
    obtain ⟨v,hv,hzv⟩ := hmean s hs
    exact ⟨⟨v,hv,(power_price hb hC hsmall hb9 (hp s hs).1 hws hzv).le⟩,
      fun t ht => (hprop s hs t ht).trans
        ((mul_le_mul_of_nonneg_left hws hC).trans (le_max_right _ _))⟩
  have hl : ∀ s t, a ≤ s → s < t → W s ≤ D →
      (∀ u ∈ Ioc s t, Z u ≤ b^16) → W t ≤ E := by
    intro s t hs hst hws hu'
    exact (hlow s t hs hst hu').trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left hws _) hC).trans (le_max_right _ _))
  have ht : ∀ s ≥ a, W s ≤ E → Z (F s) ≤ G := by
    intro s hs hws
    have hpos : 0 ≤ W s := (hp s hs).1
    have he := (hend s hs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ 1+W s by positivity)
        (show 1+W s ≤ 1+E by linarith) 8) hC)
    by_contra! h
    have hg : 1 ≤ G := le_add_of_nonneg_right
      (mul_nonneg hC (show 0 ≤ (1+E)^8 by positivity))
    have hpow := pow_le_pow_right₀ (hg.trans h.le) (show 1 ≤ 3 by decide)
    rw [pow_one] at hpow
    unfold G at h
    linarith only [he,h,hpow]
  obtain ⟨s,hs,hz',hw',hk⟩ := forced_entry hw hf hd hz h0
    (show W a ≤ D from le_max_left _ _) (show D ≤ E from le_max_left _ _)
    hh hl ht (hu G)
  exact ⟨s,hs,hz',hw',energy_price hb.le hc.le hw'.le (hp s hs).2,hk⟩

#print axioms window
#print axioms distant_scales
#print axioms local_flux
#print axioms weighted_loss
#print axioms bad_centers
#print axioms nested
#print axioms pack
#print axioms moments
#print axioms last
#print axioms reach
#print axioms forced_entry
#print axioms power_price
#print axioms energy_price
#print axioms energy_event
end FiveQuestions.Entries
