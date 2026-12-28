import LengthGrowth.LongChords.ZeroQuantitative

/-! # Strict decrease on intervals of positive physical duration -/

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

open Fiber

open Oscillation Oscillation.Rotor

open Dissipation.Gradient (squareCost)

theorem vanishing (l : 0<k) (t : 0<m) (v : 0<N (P₁ x) (P₂ x))
    (i : dissDensity k m P₁ P₂ x=0) : deriv P₁ x=0 ∧ deriv P₂ x=0 := by
  have h := inv_pos.mpr (rad_pos v)
  have j : 0<PhaseLimit.cap k (Planar.rad P₁ P₂ x)⁻¹ := by unfold PhaseLimit.cap; positivity
  rw [dissDensity] at i
  have r := (mul_eq_zero.mp i).resolve_left (one_div_pos.mpr (amp_density v t)).ne'
  let a := alongW P₁ P₂ x
  let b := acrossW P₁ P₂ x
  let A := 3/2*k^2*PhaseLimit.cap k (Planar.rad P₁ P₂ x)⁻¹^3
  let B := 3*k*PhaseLimit.cap k (Planar.rad P₁ P₂ x)⁻¹^2
  have y : 0<A := by unfold A; positivity
  have z : 0<B := by unfold B; positivity
  change A*a^2+B*b^2=0 at r
  obtain ⟨e,f⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg y.le (sq_nonneg _))
    (mul_nonneg z.le (sq_nonneg _))).mp r
  have u : gradient P₁ P₂ x=a^2+b^2 := rotated_norm v
  rw [(mul_eq_zero.mp e).resolve_left y.ne',(mul_eq_zero.mp f).resolve_left z.ne',
    zero_add,gradient,N] at u
  exact ⟨by nlinarith [sq_nonneg (deriv P₂ x)],by nlinarith [sq_nonneg (deriv P₁ x)]⟩

theorem constant_ae (c : AbsolutelyContinuousOnInterval f 0 1)
    (h : deriv f=ᵐ[sliceVol] 0) (i : x∈unitSeg) : f x=f 0 := by
  have l : AbsolutelyContinuousOnInterval f 0 x :=
    c.mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc i))
  have j : deriv f=ᵐ[volume.restrict (Ioc 0 x)] 0 :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl i.2) le_rfl) h
  rw [←sub_eq_zero,←l.integral_deriv_eq_sub,intervalIntegral.integral_of_le i.1,integral_congr_ae j]
  simp

theorem constant_impossible (p : Regular m f g P₁ P₂)
    (u : Periodic f) (v : Periodic g)
    (h : ∀ x∈unitSeg,P₁ x=P₁ 0) (j : ∀ x∈unitSeg,P₂ x=P₂ 0) : False := by
  have t : 0<N (P₁ 0) (P₂ 0) := by
    have ne : (ae sliceVol).NeBot := ae_neBot.mpr (by simp [sliceVol,Measure.restrict_eq_zero,Real.volume_Ioc])
    obtain ⟨x,i,s⟩ := (p.nz.and (ae_restrict_mem measurableSet_Ioc)).exists
    rwa [h _ (Ioc_subset_Icc_self s),j _ (Ioc_subset_Icc_self s)] at i
  have y (x) (i : x∈unitSeg) := show 0<N (P₁ x) (P₂ x) by rw [h x i,j x i];exact t
  have w {f : ℝ → ℝ} {a : ℝ} (e : Periodic f)
      (d : ∀ x∈unitSeg,HasDerivAt f (m*(a/N (P₁ 0) (P₂ 0))) x) : a=0 := by
    obtain ⟨x,_,b⟩ := exists_hasDerivAt_eq_slope f (fun _ => m*(a/N (P₁ 0) (P₂ 0)))
      zero_lt_one (fun x v => (d x v).continuousAt.continuousWithinAt)
      (fun x v => d x (Ioo_subset_Icc_self v))
    rw [show f 1=f 0 by simpa using e 0,sub_self,zero_div] at b
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp b).resolve_left p.mass.ne')).resolve_right t.ne'
  have w₁ : P₁ 0=0 := w u fun x i => by
    simpa only [invX,h _ i,j _ i] using p.dx x (y _ i)
  have w₂ : P₂ 0=0 := w v fun x i => by
    simpa only [invY,h _ i,j _ i] using p.dy x (y _ i)
  simp [N,w₁,w₂] at t

end Cap

end

/-! ## Strict capped decrease for positive limiting physical duration -/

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

open Fiber

open Oscillation Oscillation.Rotor

open Dissipation.Gradient (squareCost)

theorem active_positive (l : 0<k) (v : Visit z₁ τ μ Y₁ Y₂ σ s D)
    (j : Integrable (work μ Y₁ Y₂ s) sliceVol) (i : 0<deriv τ s) :
    0<dropAt k τ μ Y₁ Y₂ s := by
  have w := to_fiber v j
  have y : 0 ≤ᵐ[sliceVol] dissAt k μ Y₁ Y₂ s :=
    Eventually.of_forall fun _ => diss_nonneg l w.mass _ _ _
  apply mul_pos i
  rw [total,intervalIntegral.integral_of_le zero_le_one]
  apply lt_of_le_of_ne (integral_nonneg_of_ae y)
  intro t
  have h := (integral_eq_zero_iff_of_nonneg_ae y (active_cost l v j).1).mp t.symm
  have z := (w.nz.and h).mono fun x r => vanishing l w.mass r.1 r.2
  exact constant_impossible v.regular w.pf w.pg
    (fun _ i => constant_ae w.ax (z.mono fun _ b => b.1) i)
    (fun _ i => constant_ae w.ay (z.mono fun _ b => b.2) i)

theorem strict_capped (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂)
    (o : Strip t s) (z : τ t<τ s) : capped k μ Y₁ Y₂ s<capped k μ Y₁ Y₂ t := by
  obtain ⟨d,q⟩ := quantitative l v j o
  rw [←clock_read o] at q
  suffices h : 0<∫ x in Ioc t s,dropAt k τ μ Y₁ Y₂ x ∂clockVol by linarith
  have p : 0 ≤ᵐ[clockVol.restrict (Ioc t s)] dropAt k τ μ Y₁ Y₂ :=
    ae_restrict_of_ae (drop_nonneg l v)
  by_contra! b
  have y := (integral_eq_zero_iff_of_nonneg_ae p d.restrict).mp
    (le_antisymm b (integral_nonneg_of_ae p))
  have w : deriv τ=ᵐ[clockVol.restrict (Ioc t s)] 0 := by
    filter_upwards [ae_restrict_of_ae on_clock,ae_restrict_of_ae v.clocks.speed_range,
      ae_restrict_of_ae v.clocks.supported,ae_restrict_of_ae j.1,y] with x i a h r f
    rcases a.1.eq_or_lt with u|u
    · exact u.symm
    obtain ⟨_,_,_,s⟩ := v.active_visit i (h u)
    exact False.elim ((active_positive l s (r u) u).ne' f)
  have i : AbsolutelyContinuousOnInterval τ t s := v.clocks.scale.ac.mono
    (uIcc_subset_uIcc (Icc_subset_uIcc o.start) (Icc_subset_uIcc o.stop))
  have h := i.integral_deriv_eq_sub
  rw [←clock_read o,integral_congr_ae w] at h
  simp only [Pi.zero_apply,integral_zero] at h
  linarith

end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.constant_impossible
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.strict_capped
