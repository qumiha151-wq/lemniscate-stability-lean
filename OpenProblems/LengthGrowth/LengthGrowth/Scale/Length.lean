import LengthGrowth.Scale.Comparison

/-! Recovering length at a time when it is maximal. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

theorem layer_nonneg {P : ℝ → ℝ} {b R : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ R)
    (nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ P r) : 0 ≤ layer b R P :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun u => nn _ (mul_nonneg (mul_nonneg hb hr) (by positivity)))

theorem length_slice {K M : ℝ → ℝ} {C p H R : ℝ} (hr : 0 < R) (hc : 0 ≤ C)
    (hh : 0 ≤ H) (hp : p ≤ 1) (ck : ContinuousOn K (Icc 0 R))
    (rate : ∀ r ∈ Ioo 0 R, ∃ z : ℝ, HasDerivAt K z r ∧ -z ≤ C * r * M r)
    (cap : ∀ r ∈ Ioo 0 R, M r ≤ H * r ^ (-p)) :
    K 0 - K R ≤ C * H * R ^ ((2:ℝ) - p) := by
  have w : -K R - -K 0 ≤ ∫ _s in (0:ℝ)..R, C * H * R ^ ((1:ℝ) - p) := by
    apply integrate_upper hr.le (f:=fun r => -K r) ck.neg continuous_const
    intro r h
    obtain ⟨z,hd,he⟩ := rate r h
    refine ⟨-z,hd.neg,he.trans ?_⟩
    have a : r * r ^ (-p) = r ^ ((1:ℝ) - p) := by
      rw [sub_eq_add_neg,Real.rpow_add h.1,Real.rpow_one]
    have b := Real.rpow_le_rpow h.1.le h.2.le (sub_nonneg.mpr hp)
    calc
      _ ≤ C * r * (H * r ^ (-p)) :=
        mul_le_mul_of_nonneg_left (cap r h) (mul_nonneg hc h.1.le)
      _ = C * H * (r * r ^ (-p)) := by ring
      _ ≤ _ := by rw [a]; exact mul_le_mul_of_nonneg_left b (mul_nonneg hc hh)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at w
  rw [show (2:ℝ)-p=1+(1-p) by ring,Real.rpow_add hr,Real.rpow_one]
  linarith only [w]

/-- Corresponding bounds for the length kept below the cutoff. The
time rate already incorporates the quadratic Young inequality. -/
structure Resolution (b C S : ℝ) (L : ℝ → ℝ) (E D K : ℝ → ℝ → ℝ) : Prop where
  cl : Continuous L
  lp : ∀ t ∈ Icc 0 S, 0 ≤ L t
  kr : ∀ t ∈ Icc 0 S, ContinuousOn (K t) (Ici 0)
  kt : ∀ R : ℝ, 0 < R → ContinuousOn (fun s => K s R) (Icc 0 S)
  limit : ∀ t ∈ Icc 0 S, K t 0 = L t
  bound : ∀ R : ℝ, 0 < R → K 0 R ≤ L 0
  radius : ∀ t ∈ Icc 0 S, ∀ r : ℝ, 0 < r → ∃ z : ℝ,
    HasDerivAt (K t) z r ∧ -z ≤ C * r * layer b r (E t)
  time : ∀ t ∈ Ioo 0 S, ∀ r : ℝ, 0 < r → ∃ z : ℝ,
    HasDerivAt (fun s => K s r) z t ∧
    z ≤ C*r^2*layer b r (D t) + L t/(2*r^4)

namespace Resolution
variable {b A S : ℝ} {L : ℝ → ℝ} {E D K : ℝ → ℝ → ℝ} (h : Resolution b A S L E D K)
include h

theorem at_record (d : Joint D) {R t : ℝ} (hr : 0 < R) (ht : t ∈ Icc 0 S)
    (htop : t ≤ R^4) (hm : ∀ s ∈ Icc 0 t, L s ≤ L t) :
    K t R - L 0 ≤ A*R^2*(∫ s in (0:ℝ)..t, layer b R (D s)) + L t / 2 := by
  let k := fun s => K s R
  let a := L t/(2*R^4)
  let g := fun s => A*R^2*layer b R (D s)
  have cg : Continuous g := (c_layer d b R).const_mul _
  have q : k t - k 0 ≤ ∫ s in (0:ℝ)..t, g s + a := by
    apply integrate_upper ht.1 ((h.kt R hr).mono (Icc_subset_Icc_right ht.2)) (cg.add_const _)
    intro s hs
    obtain ⟨z,hd,e⟩ := h.time s ⟨hs.1,hs.2.trans_le ht.2⟩ R hr
    exact ⟨z,hd,e.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (hm s ⟨hs.1.le,hs.2.le⟩) (by positivity)))⟩
  rw [intervalIntegral.integral_add (cg.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const,smul_eq_mul,
    sub_zero] at q
  dsimp [k,g] at q
  rw [intervalIntegral.integral_const_mul] at q
  have p : t*a ≤ L t/2 := by
    have h1 : 0 ≤ a := div_nonneg (h.lp t ht) (by positivity)
    apply (mul_le_mul_of_nonneg_right htop h1).trans
    dsimp [a]
    exact le_of_eq (by field_simp)
  linarith only [q,p,h.bound R hr]

end Resolution

end

section

open Real MeasureTheory
open scoped Interval

namespace Comparison
variable {b C A R₀ E₀ S p : ℝ} {E D J K : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (h : Comparison b C R₀ E₀ S E D J)
    (hb : 0 < b) (b1 : b ≤ 1) (hc : 0 ≤ C)
    (hp : 0 < p) (small : 4*p < 1) (good : C * cost b p < 1+C)
include h hb b1 hc hp small good

theorem components {t : ℝ} (ht : t ∈ Icc 0 S) {R : ℝ} (hr : 0 < R) :
    layer b R (E t) ≤ cost b p * (R₀^p * E₀) * R^(-p) ∧
    (∫ s in (0:ℝ)..t, layer b R (D s)) ≤ cost b p * (R₀^p * E₀) * R^(-p) := by
  have u := h.split hb b1 hc hp small good ht hr
  have e := layer_nonneg hb.le hr.le (h.nnE t ht)
  have d : 0 ≤ ∫ s in (0:ℝ)..t, layer b R (D s) :=
    intervalIntegral.integral_nonneg ht.1 fun s hs =>
      layer_nonneg hb.le hr.le (h.nnD s ⟨hs.1,hs.2.trans ht.2⟩)
  constructor <;> linarith only [e,d,u]

variable (k : Resolution b A S L E D K) (ha : 0 ≤ A)
include k ha

theorem at_radius {R : ℝ} (hr : 0 < R) (hs : 0 ≤ S) (span : S ≤ R^4) :
    ∀ t ∈ Icc 0 S, L t ≤ 2*L 0 + 4*A*(cost b p*(R₀^p*E₀))*R^((2:ℝ)-p) := by
  obtain ⟨s,sh,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs)
    k.cl.continuousOn
  intro t ht
  apply (m ht).trans
  let H := cost b p * (R₀^p * E₀)
  have hh : 0 ≤ H :=
    mul_nonneg (cost_pos hb small).le (mul_nonneg (Real.rpow_nonneg h.start.le _) h.energy)
  have w := length_slice (M:=fun r => layer b r (E s)) hr ha hh
    (by linarith only [small] : p ≤ 1)
    ((k.kr s sh).mono (fun _ u => u.1)) (fun r q => k.radius s sh r q.1)
    (fun r q => (h.components hb b1 hc hp small good sh q.1).1)
  rw [k.limit s sh] at w
  have y := k.at_record h.cd hr sh (sh.2.trans span)
    (fun _ u => m ⟨u.1,u.2.trans sh.2⟩)
  have j : (∫ u in (0:ℝ)..s, layer b R (D u)) ≤ H * R^(-p) :=
    (h.components hb b1 hc hp small good sh hr).2
  have g := mul_le_mul_of_nonneg_left j (mul_nonneg ha (sq_nonneg R))
  change L s ≤ 2*L 0 + 4*A*H*R^((2:ℝ)-p)
  have e : R^((2:ℝ)-p) = R^2*R^(-p) := by
    rw [sub_eq_add_neg,Real.rpow_add hr,Real.rpow_two]
  rw [e] at w ⊢
  linarith only [w,y,g]

theorem growth (hs : 0 < S) :
    ∀ t ∈ Icc 0 S, L t ≤ 2*L 0 + 4*A*(cost b p*(R₀^p*E₀))*S^(((2:ℝ)-p)/4) := by
  have v : (S^((4:ℝ)⁻¹))^4 = S := by
    rw [← Real.rpow_mul_natCast hs.le]
    norm_num
  have r := h.at_radius hb b1 hc hp small good k ha (Real.rpow_pos_of_pos hs _) hs.le v.ge
  rw [← Real.rpow_mul hs.le,show (4:ℝ)⁻¹*(2-p)=(2-p)/4 by ring] at r
  exact r

end Comparison

end

end LengthGrowth.Scale
