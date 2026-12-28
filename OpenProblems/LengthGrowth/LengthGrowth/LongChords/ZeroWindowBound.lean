import LengthGrowth.LongChords.ZeroReturn

/-! # A local bound in both stress regimes -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

omit w₀
section
variable {E : Type*} [MeasurableSpace E] {U₁ V₁ : E → ℝ}

theorem m_grad (l : 0<k) (e : 0<d) (v : Measurable U₁) (t : Measurable V₁) :
    Measurable (fun x => grad k d (U₁ x) (V₁ x)) := by
  have c := cgrad (E:=ℝ × ℝ) (f:=Prod.fst) (g:=Prod.snd) l e continuous_fst continuous_snd
  have h := c.measurable.comp (v.prodMk t)
  exact h

theorem m_force (l : 0<k) (e : 0<d) (p : Measurable f) (q : Measurable g)
    (i : Measurable U₁) (j : Measurable V₁) (m : ℝ) :
    Measurable (fun x => force k d m f g (U₁ x) (V₁ x)) :=
  let v := j.add i
  m_grad l e (((p.comp v).sub (p.comp j)).div (measurable_const.mul i))
    (((q.comp v).sub (q.comp j)).div (measurable_const.mul i))

theorem m_gap (l : 0<k) (e : 0<d) (p : Measurable f) (q : Measurable g)
    (i : Measurable U₁) (j : Measurable V₁) (m : ℝ) :
    Measurable (fun x => gapForce k d m f g (U₁ x) (V₁ x)) :=
  (m_force l e p q i (j.sub i) m).sub (m_force l e p q i j m)

include w₀ in
theorem m_piece (l : 0<k) (e : 0<d) (i : Measurable U₁) (j : Measurable V₁) :
    Measurable (fun x => piece k d m f g P₁ P₂ (U₁ x) (V₁ x)) := by
  have d₁ := measurable_const (a:=m) |>.mul (j.sub i)
  have v := m_grad l e (((w₀.mf.comp j).sub (w₀.mf.comp i)).div d₁)
    (((w₀.mg.comp j).sub (w₀.mg.comp i)).div d₁)
  exact ((w₀.radius_ct.sqrt.measurable.comp j).pow_const 3).mul
    (((m_gap l e w₀.mf w₀.mg (continuous_abs.measurable.comp (j.sub i)) j m).pow_const 2).min
      (measurable_const.mul (v.pow_const 2)))
end

include w₀
theorem piece_int (l : 0<k) (e : 0<d) (p : Measurable A₁) (q : Measurable A₂)
    (a b) :
    IntervalIntegrable (fun x => piece k d m f g P₁ P₂ (A₁ x) (A₂ x)) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply (integrableOn_const (C:=uniformK M k d) (s:=uIoc a b) measure_Ioc_lt_top.ne).mono'
    (w₀.m_piece l e p q).aestronglyMeasurable
  exact Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (piece_nn ..)];exact w₀.piece_cap l e _ _

end Fiber
end Cap

end

/-! ## Return bound when the stress peak is small -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

def roughK (k d : ℝ) := decayK k d*(72*262144+4)

theorem rough (l : 0<k) (e : 0<d) (p : 0<r)
    (j : ∀ x∈Icc (z-4*r) (z+4*r),amplitude P₁ P₂ x≤A)
    (u : A^5≤262144*r*localD P₁ P₂ (z-4*r) (z+4*r)) :
    (∫ x in (z-2*r)..(z+2*r),piece k d m f g P₁ P₂ z x)≤
      roughK k d*r^2*localD P₁ P₂ (z-4*r) (z+4*r) := by
  have y : z-4*r≤z+4*r := by linarith
  have o : z-2*r≤z+2*r := by linarith
  have i : Icc (z-2*r) (z+2*r) ⊆ Icc (z-4*r) (z+4*r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have n := (amp_nn ..).trans (j _ (left_mem_Icc.mpr y))
  have a := (w₀.load_int o r (f z)).const_mul A
  have b := (w₀.flip.load_int o r (g z)).const_mul A
  apply le_trans (intervalIntegral.integral_mono_on o
    (w₀.piece_int l e measurable_const measurable_id' _ _) ((a.add b).const_mul (decayK k d))
      (fun x t => share_load l e p (abs_le.mpr ⟨by linarith [t.1],by linarith [t.2]⟩) (j _ (i t)) m f g))
  have d₁ := w₀.loaded p o (by linarith) (fun x h => j x (i h)) (f z)
  have d₂ := w₀.flip.loaded p o (by linarith) (fun x h => by rw [flipAmp];exact j x (i h)) (g z)
  rw [flipSmall P₂ P₁] at d₂
  have d₃ := intervalIntegral.integral_mono_interval (show z-4*r≤z-2*r by linarith)
    o (show z+2*r≤z+4*r by linarith) (Eventually.of_forall (small_nn _ _)) (w₀.amount _ _)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add a b,
    roughK,mul_assoc (decayK k d),mul_assoc (decayK k d)]
  apply mul_le_mul_of_nonneg_left _ (decay_pos ..)
  unfold localD at *
  linarith only [d₁,d₂,mul_le_mul_of_nonneg_left d₃ (sq_nonneg r),mul_le_mul_of_nonneg_left u p.le]

end Fiber
end Cap

end

/-! ## Uniform local estimate for a full return window -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

def windowK (M k d : ℝ) := max (roughK k d) (4*goodK M k)

omit w₀ in
theorem window_nn (M k d) : 0≤windowK M k d :=
  le_max_of_le_left (mul_nonneg (decay_pos ..) (by norm_num))

theorem window (l : 0<k) (e : 0<d) (p : 0<r) (z : ℝ) :
    (∫ x in (z-2*r)..(z+2*r),piece k d m f g P₁ P₂ z x)≤
      windowK M k d*r^2*localD P₁ P₂ (z-4*r) (z+4*r) := by
  have v : z-4*r≤z+4*r := by linarith
  have t := local_nn P₁ P₂ v
  obtain ⟨A,_,u,j,y,i,w⟩ := w₀.peak v
  rcases le_or_gt (A^5) (262144*r*localD P₁ P₂ (z-4*r) (z+4*r)) with h|h
  · exact (w₀.rough l e p j h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)) t)
  obtain ⟨q,s,b⟩ := w₀.cone (by linarith) j i w p h
  have h₁ : ∀ x∈Icc (z-2*r) (z+2*r),piece k d m f g P₁ P₂ z x≤
      goodK M k*r*localD P₁ P₂ (z-4*r) (z+4*r) := by
    intro x a
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_left ..)
      (pow_nonneg (amp_nn ..) 3))
    rcases (abs_nonneg (x-z)).eq_or_lt with f₁|f₁
    · have g₁ := w₀.nonneg
      simp only [←f₁,gapForce,sub_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,mul_zero,goodK]
      positivity
    have y₁ := abs_le.mpr (show -(2*r)≤x-z ∧ x-z≤2*r by constructor <;> linarith [a.1,a.2])
    exact w₀.quiet l e s b u p f₁ (by linarith [a.1]) (by linarith [a.2])
  apply le_trans (intervalIntegral.integral_mono_on (by linarith : z-2*r≤z+2*r)
    (w₀.piece_int l e measurable_const measurable_id' _ _) intervalIntegrable_const h₁)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) t)
  exact le_of_eq (by ring)

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.m_piece
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.piece_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.rough
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.window
