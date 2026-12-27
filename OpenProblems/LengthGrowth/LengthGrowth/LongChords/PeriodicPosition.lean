import LengthGrowth.LongChords.ClockMotion

/-! # The periodic Lipschitz lift of the limiting position -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

def lift (Y : ℝ → ℝ → ℝ) (t x : ℝ) := Y (trim t) (Int.fract x)

theorem period (Y : ℝ → ℝ → ℝ) (t) : Periodic (lift Y t) :=
  fun x => by simp only [lift,Int.fract_add_one]

theorem rem_mem (x : ℝ) : Int.fract x∈Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem window3 (i : x∈Icc (0:ℝ) 1) : x∈Icc (0:ℝ) 3 := ⟨i.1,i.2.trans (by norm_num)⟩

theorem lift_eq (i : Converge ps (u₁.pos J) C Y) (k : t∈Icc 0 1)
    (j : x∈Icc (0:ℝ) 3) : lift Y t x=Y t x := by
  rw [lift,trim_eq k]
  have a := i.2.1.tendsto_at (show (t,Int.fract x)∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 3 from
    ⟨k,window3 (rem_mem x)⟩)
  have b := i.2.1.tendsto_at (show (t,x)∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 3 from ⟨k,j⟩)
  apply tendsto_nhds_unique _ b
  apply a.congr'
  refine Eventually.of_forall fun n => ?_
  have r : Periodic (values ps (u₁.pos J) n t) := by
    rw [←frame_position u₁ J n t k]
    exact Frenet.Axis.loop _
  change values ps (u₁.pos J) n t (Int.fract x)=values ps (u₁.pos J) n t x
  simpa only [Int.fract,zsmul_eq_mul,mul_one] using r.sub_zsmul_eq (x:=x) ⌊x⌋

theorem c_nonneg (i : Converge ps (u₁.pos J) C Y) : 0≤C := by
  have d := i.2.2 0 (by simp) 0 (by simp) 1 (by norm_num)
  simpa only [dist_zero_left,Real.norm_eq_abs,abs_one,mul_one] using dist_nonneg.trans d

theorem ordered_dist (i : Converge ps (u₁.pos J) C Y) (t) (v : x≤y) :
    dist (lift Y t x) (lift Y t y)≤C*dist x y := by
  have d := c_nonneg i
  by_cases h : 1≤y-x
  · have a := rem_mem x
    have b := rem_mem y
    apply (i.2.2 _ (trim_mem t) _ (window3 a) _ (window3 b)).trans
    apply mul_le_mul_of_nonneg_left _ d
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr v),abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,h]
  have b : y-⌊x⌋∈Icc (0:ℝ) 3 := by
    have r := Int.floor_le x
    have j := Int.lt_floor_add_one x
    exact ⟨by linarith,by linarith⟩
  have a : lift Y t y=Y (trim t) (y-⌊x⌋) := by
    rw [←lift_eq i (trim_mem t) b]
    simp only [lift,trim_eq (trim_mem t),Int.fract_sub_intCast]
  rw [a]
  apply (i.2.2 _ (trim_mem t) _ (window3 (rem_mem x)) _ b).trans
  rw [Int.fract,dist_sub_right]

theorem lip (i : Converge ps (u₁.pos J) C Y) (t) : LipschitzWith C.toNNReal (lift Y t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (c_nonneg i)]
  rcases le_total x y with e|e
  · exact ordered_dist i t e
  rw [dist_comm,dist_comm x y]
  exact ordered_dist i t e
end Balance
end Material
end Recovery

end

/-! ## Continuity and recovery of the spatial derivative on the lift -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

theorem lift_time (i : Converge ps (u₁.pos J) C Y) (t) :
    TendstoUniformly (lift Y) (lift Y t) (𝓝 t) := by
  have u := field_ct (R:=Y) (i.1.mono (fun _ p => ⟨p.1,window3 p.2⟩))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε e
  filter_upwards [Metric.tendsto_nhds.mp (u.tendsto t) ε e] with r h
  intro x
  let w : Icc (0:ℝ) 1 := ⟨Int.fract x,rem_mem x⟩
  have y : dist (field (Y (trim t)) w) (field (Y (trim r)) w)≤
      dist (field (Y (trim t))) (field (Y (trim r))) := ContinuousMap.dist_apply_le_dist w
  rw [field_eq (slice_ct i (trim_mem t)),field_eq (slice_ct i (trim_mem r))] at y
  exact y.trans_lt ((dist_comm _ _).trans_lt h)

theorem joint (i : Converge ps (u₁.pos J) C Y) : Continuous (Function.uncurry (lift Y)) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨t,x⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  have y := (lip i t).continuous.comp (continuous_snd (X:=ℝ))
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually
    (Metric.tendstoUniformly_iff.mp (lift_time i t) (ε/2) (half_pos e)),
    Metric.tendsto_nhds.mp (y.tendsto (t,x)) (ε/2) (half_pos e)] with r h k
  change dist (lift Y r.1 r.2) (lift Y t x)<ε
  apply (dist_triangle _ (lift Y t r.2) _).trans_lt
  rw [dist_comm (lift Y r.1 r.2)]
  exact (add_lt_add (h r.2) k).trans_eq (add_halves ε)

theorem deriv_loop (p : Periodic X) : Periodic (deriv X) := by
  intro x
  rw [←deriv_comp_add_const X 1 x,show (fun y => X (y+1))=X from funext p]

theorem slope_bound (i : Converge ps (u₁.pos J) C Y) (t x) : |deriv (lift Y t) x|≤C := by
  simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (c_nonneg i)] using
    norm_deriv_le_of_lipschitz (x₀:=x) (lip i t)

theorem slope_eq (i : Converge ps (u₁.pos J) C Y) (k : t∈Icc 0 1) :
    deriv (lift Y t)=ᵐ[clockVol] grad Y t := by
  rw [show clockVol=volume.restrict (Ioo (0:ℝ) 1) by
    exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x l
  have e : EqOn (lift Y t) (Y t) (Icc 0 1) := fun _ a => lift_eq i k (window3 a)
  exact (derivWithin_of_mem_nhds (f:=lift Y t) (Icc_mem_nhds l.1 l.2)).symm.trans
    (derivWithin_congr e (e (Ioo_subset_Icc_self l)))

theorem lifted_field (i : Converge ps (u₁.pos J) C Y) (k : t∈Icc 0 1) :
    field (lift Y t)=field (Y t) := by
  ext x
  rw [field_eq (lip i t).continuous.continuousOn,field_eq (slice_ct i k)]
  exact lift_eq i k (window3 x.property)
end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.period
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rem_mem
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.window3
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.lift_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.c_nonneg
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ordered_dist
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.lift_time
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.deriv_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.slope_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.slope_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.lifted_field
