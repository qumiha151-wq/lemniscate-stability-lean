import LengthGrowth.LongChords.WeightedSelection

/-! # Weak convergence of the speeds of the physical clocks -/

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

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

def Flow.alpha (p : Flow T K M) (s : ℝ) := p.span/(1+p.loss (p.phys s))

namespace Flow
variable (p : Flow T K M)

theorem speed_bounds (s) : p.alpha s∈Icc 0 (T+M^2) := by
  have a := p.span_pos
  have l := p.pos_loss (p.phys s)
  exact ⟨div_nonneg a.le (by positivity),
    (div_le_self a.le (le_add_of_nonneg_right l)).trans p.span_up⟩

theorem loss_bound (i : 0<a) (j : a≤p.alpha s) :
    p.loss (p.phys s)≤(T+M^2)/a := by
  have r := p.pos_loss (p.phys s)
  have u := (le_div_iff₀ (by linarith : 0<1+p.loss (p.phys s))).mp j
  rw [le_div_iff₀ i]
  linarith only [i,u,p.span_up]

theorem alpha_ct : ContinuousOn p.alpha (Icc 0 1) := by
  have h := p.cl.comp p.lipschitz.1.continuousOn (fun _ l => (p.within l).1)
  exact continuousOn_const.div (continuousOn_const.add h)
    (fun s _ => (show 0<1+p.loss (p.phys s) from by linarith [p.pos_loss (p.phys s)]).ne')

theorem alpha_prim (i : x∈Icc 0 1) : prim p.alpha x=p.phys x := by
  have v : AbsolutelyContinuousOnInterval p.phys 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le zero_le_one]
    exact p.lipschitz.1
  have j : AbsolutelyContinuousOnInterval p.phys 0 x :=
    v.mono (by rw [uIcc_of_le i.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right i.2)
  have e : prim p.alpha x=∫ s in (0:ℝ)..x,deriv p.phys s := by
    rw [prim,intervalIntegral.integral_of_le i.1,intervalIntegral.integral_of_le i.1,
      ←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s o
    exact (p.derivative ⟨o.1,o.2.trans_le i.2⟩).deriv.symm
  rw [e,j.integral_deriv_eq_sub,p.initial,sub_zero]

end Flow

end Material
end Recovery

end

/-! ## The limit clock speed and interval tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

open Phase.Time
open Evolution.IntervalTests

theorem square_bound (i : IntervalIntegrable f volume 0 1)
    (e : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),|f x|≤C) :
    Phase.Sq 1 f ∧ ‖embed 1 f‖≤|C| := by
  have q := (i.1.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable
  have l : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),‖f x^2‖≤C^2 := by
    filter_upwards [e] with x k
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) k 2
  have z : Phase.Sq 1 f :=
    ⟨i,(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrable_const _).mono' q l)⟩
  refine ⟨z,?_⟩
  have h : ‖embed 1 f‖^2≤|C|^2 := by
    rw [norm_sq z,Evolution.sq,Recovery.total,intervalIntegral.integral_of_le zero_le_one,sq_abs]
    have r := norm_integral_le_of_norm_le_const (f:=fun x => f x^2) l
    rw [Real.norm_eq_abs] at r
    simpa [Measure.real] using (le_trans (le_abs_self _) r)
  exact le_of_sq_le_sq h (abs_nonneg _)

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl

theorem bounds (i : x∈Ioo 0 1) : deriv τ x∈Icc 0 (T+M^2) := by
  have p := Icc_mem_nhds i.1 i.2
  have l : LipschitzOnWith (T+M^2).toNNReal τ (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x q y r =>
      le_of_tendsto_of_tendsto' ((cl.physical.tendsto_at q).dist (cl.physical.tendsto_at r))
        tendsto_const_nhds (fun n => (ps n).lipschitz.1.dist_le_mul _ q _ r)
  have a := (ps 0).duration
  have k := norm_deriv_le_of_lipschitzOn p l
  rw [Real.norm_eq_abs,Real.coe_toNNReal _ (by positivity)] at k
  exact ⟨(derivWithin_of_mem_nhds p (f:=τ)) ▸ cl.scale.ordered.derivWithin_nonneg,
    (le_abs_self _).trans k⟩

theorem primitive_speed (i : x∈Icc 0 1) :
    Tendsto (fun n => prim (ps n).alpha x) atTop (𝓝 (prim (deriv τ) x)) := by
  have d := cl.scale.ac.mono (show uIcc 0 x ⊆ uIcc 0 1 by
    rw [uIcc_of_le i.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right i.2)
  rw [prim,d.integral_deriv_eq_sub,cl.scale.start,sub_zero]
  exact (cl.physical.tendsto_at i).congr' (Eventually.of_forall fun n => ((ps n).alpha_prim i).symm)

end Clocks

end Material
end Recovery

end

/-! ## From interval probes to weak convergence in the Hilbert space -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

open Phase.Time
open Evolution.IntervalTests

theorem weak_intervals {W : ℕ → L} {w : L} (a : ∀ n,‖W n‖≤C)
    (m : ∀ x∈Icc 0 1,Tendsto (fun n => ∫ s in 0..x,W n s)
      atTop (𝓝 (∫ s in 0..x,w s))) (y : L) :
    Tendsto (fun n => inner ℝ y (W n)) atTop (𝓝 (inner ℝ y w)) := by
  have h : y∈closure (↑(observed W w) : Set L) := by
    rw [←Submodule.topologicalClosure_coe,dense m]
    exact Submodule.mem_top
  have p := (norm_nonneg _).trans (a 0)
  have i : 0<C+‖w‖+1 := by positivity
  apply Metric.tendsto_nhds.mpr
  intro δ z
  obtain ⟨v,j,k⟩ := Metric.mem_closure_iff.mp h (δ/2/(C+‖w‖+1)) (by positivity)
  have u : Tendsto (fun n => inner ℝ v (W n)) atTop (𝓝 (inner ℝ v w)) := j
  rw [dist_eq_norm,lt_div_iff₀ i] at k
  have d (b : L) : dist (inner ℝ y b) (inner ℝ v b)≤‖y-v‖*‖b‖ := by
    rw [dist_eq_norm,←inner_sub_left]
    exact norm_inner_le_norm _ _
  filter_upwards [Metric.tendsto_nhds.mp u _ (half_pos z)] with n q
  have g := (d (W n)).trans (mul_le_mul_of_nonneg_left (a n) (norm_nonneg _))
  linarith only [q,k,g,d w,norm_nonneg (y-v),
    dist_triangle (inner ℝ y (W n)) (inner ℝ v (W n)) (inner ℝ y w),
    dist_triangle_right (inner ℝ v (W n)) (inner ℝ y w) (inner ℝ v w)]

theorem embed_product (j : Phase.Sq 1 f) (k : Phase.Sq 1 g) :
    inner ℝ (embed 1 f) (embed 1 g)=∫ x in Ioc 0 1,f x*g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_embed j,coe_embed k] with x a b
  rw [a,b,Real.inner_apply,mul_comm]

end Material
end Recovery

end

/-! ## Weak convergence of the clock speeds against square-integrable tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

open Phase.Time
open Evolution.IntervalTests

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl

theorem weak_square (j : Phase.Sq 1 f) :
    Tendsto (fun n => ∫ s in Ioc 0 1,f s*(ps n).alpha s) atTop
      (𝓝 (∫ s in Ioc 0 1,f s*deriv τ s)) := by
  have i (n) := square_bound (C:=T+M^2)
    ((ps n).alpha_ct.intervalIntegrable_of_Icc zero_le_one)
    (Eventually.of_forall fun x => by
      rw [abs_of_nonneg ((ps n).speed_bounds x).1]
      exact ((ps n).speed_bounds x).2)
  have k : Phase.Sq 1 (deriv τ) := by
    apply (square_bound cl.scale.ac.intervalIntegrable_deriv (C:=T+M^2) ?_).1
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x h
    rw [abs_of_nonneg (cl.bounds h).1]
    exact (cl.bounds h).2
  have u := weak_intervals (w:=embed 1 (deriv τ)) (fun n => (i n).2)
    (by
      intro x z
      simp only [integral_embed k z]
      exact (cl.primitive_speed z).congr' (Eventually.of_forall fun n =>
        (integral_embed (i n).1 z).symm)) (embed 1 f)
  rw [←embed_product j k]
  exact u.congr' (Eventually.of_forall fun n => embed_product j (i n).1)

end Clocks

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.alpha_prim
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.speed_bounds
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.loss_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.square_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.bounds
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.primitive_speed
#print axioms LengthGrowth.LongChords.Recovery.Material.weak_intervals
#print axioms LengthGrowth.LongChords.Recovery.Material.embed_product
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.weak_square
