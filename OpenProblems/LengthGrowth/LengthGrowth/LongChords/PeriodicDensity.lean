import LengthGrowth.LongChords.PhaseVelocityBounds

/-! # Periodic square-integrable tests on a circle of arbitrary length -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

def stitch (f : ℝ → ℝ) (n : ℕ) (x : ℝ) := f x-x^(n+1)*(f 1-f 0)

theorem stitch_end (f n) : stitch f n 0=stitch f n 1 := by
  simp [stitch]

theorem repeat_ct (i : Continuous f) (e : f 0=f 1) : Continuous (repeatValue f) := by
  have d : ContinuousOn (Function.uncurry fun _ : ℝ => f) (univ ×ˢ Icc (0:ℝ) 1) :=
    (i.comp continuous_snd).continuousOn
  exact d.comp_fract continuous_id (fun _ => e)

theorem stitch_ct (i : Continuous f) (n) : Continuous (repeatValue (stitch f n)) :=
  repeat_ct (by unfold stitch;fun_prop) (stitch_end _ _)

theorem stitch_close (i : Continuous f) :
    Tendsto (fun n => rms 1 (fun x => f x-repeatValue (stitch f n) x)) atTop (𝓝 0) := by
  let F := fun n x => (f x-repeatValue (stitch f n) x)^2
  have e (n x) (v : x∈Icc (0:ℝ) 1) : F n x=(x^(n+1)*(f 1-f 0))^2 := by
    unfold F
    rw [repeat_on (stitch_end f n) v,stitch,sub_sub_cancel]
  have g : Tendsto (fun n => ∫ x,F n x ∂clockVol) atTop (𝓝 (∫ _ : ℝ,(0:ℝ) ∂clockVol)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (f 1-f 0)^2)
      (fun n => (show Continuous (F n) from (i.sub (stitch_ct i n)).pow 2).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards [on_clock] with x u
      rw [e n x u,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_nonneg u.1 _)
        (pow_le_one₀ u.1 u.2))
    filter_upwards [interior_ae] with x u
    simp only [e _ _ (Ioo_subset_Icc_self u),pow_succ x]
    simpa using! (((tendsto_pow_atTop_nhds_zero_of_lt_one u.1.le u.2).mul_const x).mul_const
      (f 1-f 0)).pow 2
  rw [integral_zero] at g
  have h := g.sqrt
  rw [Real.sqrt_zero] at h
  simpa only [rms,Phase.normSq,F,intervalIntegral.integral_of_le zero_le_one,clockVol] using! h

def DenseTests (P : ℝ) (v : ℕ → ℝ → ℝ) :=
  (∀ n,ContDiff ℝ 1 (v n) ∧ Function.Periodic (v n) P) ∧
  ∀ f,Phase.Sq P f → ∀ ε : ℝ,0<ε → ∃ n,rms P (fun x => f x-v n x)<ε

theorem rms_chain (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g) (k : Phase.Sq P q) :
    rms P (fun x => f x-q x)≤rms P (fun x => f x-g x)+rms P (fun x => g x-q x) := by
  rw [rms_sub p i k,rms_sub p i j,rms_sub p j k]
  exact dist_triangle _ _ _

end Balance
end Material
end Recovery

end

/-! ## Countable periodic tests dense on a general spatial circle -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

theorem dense_unit : ∃ v,DenseTests 1 v := by
  obtain ⟨w,k⟩ := countable_tests
  refine ⟨fun n => (w n).value,fun n => ⟨test_c1 (w n),(w n).pv⟩,?_⟩
  intro f i ε p
  obtain ⟨v,a,l⟩ := approx_sq i
  have q : Tendsto (fun n => rms 1 (fun x => f x-v n x)) atTop (𝓝 0) := by
    have b := l.sqrt
    rw [Real.sqrt_zero] at b
    simpa only [rms,Phase.normSq,total,sub_sq_comm (f _) (v _ _)] using! b
  obtain ⟨n,u⟩ := (q.eventually (gt_mem_nhds (half_pos p))).exists
  have t := (a n).continuous
  obtain ⟨r,e⟩ := ((stitch_close t).eventually (gt_mem_nhds (half_pos (half_pos p)))).exists
  have j := stitch_ct t r
  obtain ⟨z,g⟩ := k _ j (repeat_loop _) _ (half_pos (half_pos p))
  refine ⟨z,lt_of_le_of_lt (rms_chain zero_lt_one i (ct_sq t) (ct_sq (w z).cv)) ?_⟩
  have y := rms_chain zero_lt_one (ct_sq t) (ct_sq j) (ct_sq (w z).cv)
  have h := rms_le_bound zero_lt_one (sq_sub (ct_sq j) (ct_sq (w z).cv)) g
  rw [Real.sqrt_one,one_mul] at h
  exact lt_of_lt_of_eq (add_lt_add u
    (lt_of_le_of_lt y ((add_lt_add_of_lt_of_le e h).trans_eq (add_halves _)))) (add_halves _)

theorem rescale_sq (p : 0<P) (i : Phase.Sq P f) : Phase.Sq 1 (fun x => f (P*x)) := by
  have h := i.1.comp_mul_left (c:=P)
  have g := i.2.comp_mul_left (c:=P)
  rw [zero_div,div_self p.ne'] at h g
  exact ⟨h,g⟩

theorem rms_rescale (p : 0<P) (f g : ℝ → ℝ) :
    rms P (fun x => f x-g (x/P))=√P*rms 1 (fun x => f (P*x)-g x) := by
  rw [rms,rms,←Real.sqrt_mul p.le,Phase.normSq,Phase.normSq]
  have e := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun y => (f y-g (y/P))^2) p.ne'
  simp only [mul_div_cancel_left₀ _ p.ne',mul_zero,mul_one,smul_eq_mul] at e
  rw [e,mul_inv_cancel_left₀ p.ne']

theorem dense_period (p : 0<P) : ∃ v,DenseTests P v := by
  obtain ⟨v,u,f⟩ := dense_unit
  refine ⟨fun n x => v n (x/P),fun n => ⟨(u n).1.comp (contDiff_id.div_const P),?_⟩,?_⟩
  · intro x
    dsimp only
    rw [add_div,div_self p.ne',(u n).2]
  intro g j ε k
  obtain ⟨n,h⟩ := f _ (rescale_sq p j) _ (div_pos k (Real.sqrt_pos.mpr p))
  refine ⟨n,?_⟩
  rw [rms_rescale p,mul_comm]
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr p)).mp h

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.stitch_close
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_chain
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.dense_unit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rescale_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_rescale
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.dense_period
