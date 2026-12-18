import SolitonClassification.Paired.Refinement

/-! # Comparing two different arclength measures -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

def cut (a ω₀ ε x : ℝ) := (2*edgeCos ω₀+(1-edgeCos ω₀)*cos (x-ω₀*π/2))/
  max ε (K a (hgt (x/ω₀)))

theorem cut_cont {ε : ℝ} (a ω₀ : ℝ) (h : 0 < ε) : Continuous (cut a ω₀ ε) := by
  have i : ∀ x, max ε (K a (hgt (x/ω₀))) ≠ 0 := fun x => (h.trans_le (le_max_left _ _)).ne'
  unfold cut K y U W hgt
  fun_prop (disch := exact i)

namespace Leaf
variable {a ω₀ β s ε : ℝ} (C : Leaf a ω₀ β)

def portion (ε s : ℝ) := cut a ω₀ ε (C.θ s)*C.k s
def common := ∫ s in C.l..C.r,C.f s*C.g s

theorem cportion (h : 0 < ε) : Continuous (C.portion ε) :=
  ((cut_cont a ω₀ h).comp C.cθ).mul C.ck

theorem portion_eq (ε s : ℝ) : C.portion ε s=C.k s/max ε (K a (C.t s))*C.g s := by
  unfold portion cut g testCos mid t x
  ring

theorem angle_density (h : 0 < ε) :
    (∫ s in C.l..C.r,C.portion ε s) = ∫ x in 0..(ω₀*π),cut a ω₀ ε x := by
  have e := intervalIntegral.integral_comp_mul_deriv (a:=C.l) (b:=C.r)
    (fun s _ => C.dθ s) C.ck.continuousOn (cut_cont a ω₀ h)
  rw [C.left,C.right] at e
  exact e

theorem interior_ae : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc C.l C.r → s ∈ Ioo C.l C.r := by
  rw [uIoc_of_le C.lr.le]
  have i : ∀ᵐ s : ℝ ∂volume, s ≠ C.r := by simp [ae_iff]
  filter_upwards [i] with s ne h
  exact ⟨h.1,h.2.lt_of_ne ne⟩

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

variable (m : C.M ≤ 0.45*(1/2))
include m

theorem portion_bound (ε : ℝ) (hs : s ∈ Ioo C.l C.r) :
    ‖C.portion ε s‖ ≤ 1.12*C.g s := by
  have i := C.Kp hs
  have u := C.kn s hs
  rw [Real.norm_eq_abs,C.portion_eq,abs_of_nonneg
    (mul_nonneg (div_nonneg u (i.le.trans (le_max_right _ _))) (C.gnn hs))]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_left u i (le_max_right ε _)).trans (C.close m hs).2) (C.gnn hs)

theorem lim_portion :
    Tendsto (fun ε => ∫ s in C.l..C.r,C.portion ε s) (𝓝[>] (0:ℝ)) (𝓝 C.common) := by
  have j : Continuous (fun s => 1.12*C.g s) := continuous_const.mul C.cg
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F:=C.portion) (fun s => 1.12*C.g s) _ _ (j.intervalIntegrable _ _) _
  · filter_upwards [self_mem_nhdsWithin] with ε h
    exact (C.cportion h).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => C.interior_ae.mono fun s i h => C.portion_bound m ε (i h)
  filter_upwards [C.interior_ae] with s i h
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_lt_nhds (C.Kp (i h))).filter_mono nhdsWithin_le_nhds] with ε he
  rw [C.portion_eq,max_eq_right he.le]
  rfl

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem common_limit (m : C.M ≤ 0.45*(1/2)) :
    Tendsto (fun ε => ∫ x in 0..(ω₀*π),cut a ω₀ ε x) (𝓝[>] (0:ℝ)) (𝓝 C.common) := by
  apply (C.lim_portion m).congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact C.angle_density h

theorem common_integrable (m : C.M ≤ 0.45*(1/2)) :
    IntervalIntegrable (fun s => C.f s*C.g s) volume C.l C.r := by
  have v : Continuous (fun s => K a (C.t s)) := by
    have i := C.ct
    unfold K y U W
    fun_prop
  have j : Continuous (fun s => 1.12*C.g s) := continuous_const.mul C.cg
  apply (j.intervalIntegrable _ _).mono_fun'
    ((C.ck.measurable.div v.measurable).mul C.cg.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc,ae_restrict_of_ae C.interior_ae] with s h t
  have i := t h
  change ‖C.f s*C.g s‖ ≤ 1.12*C.g s
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (C.fpos i) (C.gnn i))]
  exact mul_le_mul_of_nonneg_right (C.close m i).2 (C.gnn i)

theorem common_bounds (m : C.M ≤ 0.45*(1/2)) :
    0.87*C.weightInt ≤ C.common ∧ C.common ≤ 1.12*C.weightInt := by
  have j := C.common_integrable m
  unfold common weightInt
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul 1.12]
  constructor
  · apply intervalIntegral.integral_mono_on_of_le_Ioo C.lr.le
      ((continuous_const.mul C.cg).intervalIntegrable _ _) j
    exact fun s hs => mul_le_mul_of_nonneg_right (C.close m hs).1 (C.gnn hs)
  apply intervalIntegral.integral_mono_on_of_le_Ioo C.lr.le j
    ((continuous_const.mul C.cg).intervalIntegrable _ _)
  exact fun s hs => mul_le_mul_of_nonneg_right (C.close m hs).2 (C.gnn hs)

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

variable (u : (C.size+Y.size)*(C.bend+Y.bend) ≤ 36*π)
include u

theorem common_eq : C.common=Y.common :=
  tendsto_nhds_unique (C.common_limit (J.final_control u).1)
    (Y.common_limit (J.final_control u).2)

theorem fair :
    C.weightInt ≤ 0.6*(C.weightInt+Y.weightInt) ∧
    Y.weightInt ≤ 0.6*(C.weightInt+Y.weightInt) := by
  obtain ⟨i,j⟩ := J.final_control u
  obtain ⟨p,q⟩ := C.common_bounds i
  obtain ⟨r,t⟩ := Y.common_bounds j
  constructor <;> linarith only [p,q,r,t,J.common_eq u]

theorem charge :
    (0.54*C.M+0.013* |a|)*C.weightInt+(0.54*Y.M+0.013* |a|)*Y.weightInt ≤
    0.159* |a| *(2*edgeCos ω₀*(C.size+Y.size)) := by
  obtain ⟨i,j⟩ := J.fair u
  have v : 0 ≤ C.weightInt+Y.weightInt := by linarith
  rw [←J.total_weight]
  linarith only [mul_le_mul_of_nonneg_left i C.mn,mul_le_mul_of_nonneg_left j Y.mn,
    mul_le_mul_of_nonneg_right (J.fine u) v,mul_nonneg (abs_nonneg a) v]

end Joined

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

variable (u : (C.size+Y.size)*(C.bend+Y.bend) ≤ 36*π)
include u

theorem boundary_charge :
    (1+edgeCos ω₀)* |4*edgeCos ω₀*a*slope a ω₀| ≤
      0.159* |a| *(2*edgeCos ω₀*(C.size+Y.size)) := by
  obtain ⟨i,j⟩ := J.final_control u
  have w := C.jump_le i
  have z := Y.jump_le j
  have h : 0 ≤ 1+edgeCos ω₀ := by linarith [C.band.edge_pos]
  have r := abs_add_le (C.mean-2*edgeCos ω₀*a*slope a ω₀) (Y.mean-2*edgeCos ω₀*a*slope a ω₀)
  rw [show C.mean-2*edgeCos ω₀*a*slope a ω₀+(Y.mean-2*edgeCos ω₀*a*slope a ω₀) =
    -(4*edgeCos ω₀*a*slope a ω₀) by linarith only [J.total_mean],abs_neg] at r
  exact (mul_le_mul_of_nonneg_left r h).trans (by rw [mul_add];exact (add_le_add w z).trans (J.charge u))

theorem vanish : a=0 := by
  have e := C.band.edge_pos
  have f := C.band.edge
  have h : 0 < edgeCos ω₀ := by linarith
  have w : 0 < slope a ω₀ := by linarith
  have r := J.boundary_charge u
  rw [abs_mul,abs_mul,abs_of_pos w,abs_of_pos (show 0 < 4*edgeCos ω₀ by positivity)] at r
  by_contra i
  have q : 0 < 2*edgeCos ω₀* |a| := mul_pos (by positivity) (abs_pos.mpr i)
  have b : 2*(1+edgeCos ω₀)*slope a ω₀ ≤ 0.159*(C.size+Y.size) := by
    apply le_of_mul_le_mul_left _ q
    linarith only [r]
  linarith [J.size_le u,mul_le_mul_of_nonneg_right e w.le]

end Joined

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.cut_cont
#print axioms ClosedSimilarity.Paired.Leaf.angle_density
#print axioms ClosedSimilarity.Paired.Leaf.interior_ae
#print axioms ClosedSimilarity.Paired.Leaf.portion_bound
#print axioms ClosedSimilarity.Paired.Leaf.lim_portion
#print axioms ClosedSimilarity.Paired.Leaf.common_limit
#print axioms ClosedSimilarity.Paired.Leaf.common_integrable
#print axioms ClosedSimilarity.Paired.Leaf.common_bounds
#print axioms ClosedSimilarity.Paired.Joined.common_eq
#print axioms ClosedSimilarity.Paired.Joined.fair
#print axioms ClosedSimilarity.Paired.Joined.charge
#print axioms ClosedSimilarity.Paired.Joined.boundary_charge
#print axioms ClosedSimilarity.Paired.Joined.vanish
