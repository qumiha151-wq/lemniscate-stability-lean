import LengthGrowth.Winding.Rates
import LengthGrowth.Winding.Excursion

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

structure Peak (P : ℝ → ℂ) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  above : 41/40 < ‖P s‖
  greatest : ∀ t, 0 ≤ t → ‖P t‖ ≤ ‖P s‖

theorem RoundEnd.peak (h : RoundEnd K P C) (d : 41/40 < ‖P (5/4)‖) : ∃ s, Peak P s := by
  have ht : Tendsto (fun s : ℝ => C * Winding.tail s) atTop (𝓝 0) := by
    simpa using (tail_limits (L := id) tendsto_id).1.const_mul C
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (1/40) (by norm_num))
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun t => (h.law t).continuousAt
  have hr : (5/4:ℝ) ∈ Icc (0:ℝ) (max b (5/4)) := ⟨by norm_num,le_max_right _ _⟩
  obtain ⟨s,hs,q⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hr⟩ hc.norm.continuousOn
  have l : 41/40 < ‖P s‖ := d.trans_le (q hr)
  refine ⟨s,hs.1,l,fun t ht => ?_⟩
  rcases le_total t (max b (5/4)) with v|v
  · exact q ⟨ht,v⟩
  have u := (h.tail t ht).trans_lt (hb t ((le_max_left ..).trans v))
  have z := norm_le_norm_sub_add (P t) (-I)
  rw [sub_neg_eq_add,norm_neg,norm_I] at z
  linarith only [l,u,z]

/-- The image information needed from the four reflected arcs. The
parameter on the complete curve need not have constant speed. -/
structure ImageData (r : ℝ) (X Y : ℝ → ℂ) : Prop where
  pos : 0 < r
  upper : ∀ u : ℝ, ∃ z ∈ Icc (0:ℝ) 1, ‖Y u‖ = r * ‖X z‖
  pairwise : ∀ z ∈ Icc (0:ℝ) 1, (r:ℂ)*X z ∈ range Y ∧ -((r:ℂ)*X z) ∈ range Y

theorem ImageData.at_origin {r : ℝ} {Y : ℝ → ℂ} (h : ImageData r X Y)
    (e : X 0 = 0) : (0:ℂ) ∈ range Y := by
  simpa [e] using (h.pairwise 0 ⟨le_rfl,zero_le_one⟩).1

theorem ImageData.diameter {r s : ℝ} {Y : ℝ → ℂ} (g : ImageData r X Y)
    (h : Approximation K P C L ε k X T) (peak : Peak P s) (hs : s ≤ L) :
    |Metric.diam (range Y) / r - 2 * ‖P s‖| ≤ 2 * (L*ε*(C+1)) := by
  have hr := g.pos
  have hp := h.pos
  let B := ‖P s‖ + L*ε*(C+1)
  have hu (u : ℂ) (h₀ : u ∈ range Y) : ‖u‖ ≤ r*B := by
    obtain ⟨u,rfl⟩ := h₀
    obtain ⟨z,hz,e⟩ := g.upper u
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hr.le
    unfold B
    linarith only [peak.greatest _ (mul_nonneg hp.le hz.1),(abs_le.mp (h.radial hz)).2]
  have distb (x : ℂ) (hx : x ∈ range Y) (y : ℂ) (hy : y ∈ range Y) :
      dist x y ≤ r*B + r*B := by
    rw [dist_eq_norm]
    exact (norm_sub_le x y).trans (add_le_add (hu x hx) (hu y hy))
  have hb : Bornology.IsBounded (range Y) :=
    Metric.isBounded_iff.mpr ⟨_,fun {x} hx {y} hy => distb x hx y hy⟩
  have z : s/L ∈ Icc (0:ℝ) 1 := ⟨div_nonneg peak.nonneg hp.le,
    (div_le_one hp).mpr hs⟩
  rw [abs_le]
  constructor
  · obtain ⟨u,v⟩ := g.pairwise _ z
    have hh := Metric.dist_le_diam_of_mem hb u v
    rw [dist_eq_norm,sub_neg_eq_add,← two_mul,norm_mul,norm_mul,norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hh
    have he := (abs_le.mp (h.radial z)).1
    rw [mul_div_cancel₀ _ hp.ne'] at he
    rw [le_sub_iff_add_le,le_div_iff₀ hr]
    linarith only [hh,mul_le_mul_of_nonneg_right he hr.le]
  · have h₀ := hu _ (g.at_origin h.start)
    rw [norm_zero] at h₀
    have hd := Metric.diam_le_of_forall_dist_le (add_nonneg h₀ h₀) distb
    rw [sub_le_iff_le_add,div_le_iff₀ hr]
    unfold B at hd
    linarith only [hd]

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.RoundEnd.peak
#print axioms LengthGrowth.Winding.ImageData.diameter
