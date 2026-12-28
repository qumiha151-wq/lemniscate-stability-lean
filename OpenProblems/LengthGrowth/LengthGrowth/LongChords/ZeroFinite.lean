import LengthGrowth.LongChords.ZeroVelocityErrors

/-! # Finite phase balance with a bounded scale boundary -/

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

namespace Finite
variable (z₂ : Cohort ps c)

def boundaryLimit (T M c k) := 4/k*((1+limitSize c M)*limitSize c M*(T+M^2))

theorem pressure_bound (u : Axis K ε m) (r : 0≤β) (b : β+β*u.cost≤D) :
    total (fun x => |β*u.drift x|)≤(1+K)*K*D := by
  simp only [abs_mul,abs_of_nonneg r,total_scale]
  have a := u.nonneg
  have h := pow_le_one₀ u.scale.le u.small (n:=2)
  have l := (mul_le_mul_of_nonneg_left h r)
  have k : β*(u.cost+ε^2)≤D := by linarith only [l,b]
  apply (mul_le_mul_of_nonneg_left u.abs_drift r).trans
  rw [mul_left_comm β]
  exact mul_le_mul_of_nonneg_left k (by positivity)

theorem boundary_cap (l : 0<k) (e : 0<d) (i : 0<h) (n : ℕ) (p : s∈unitSeg) :
    |boundary z₂ k d n s h|≤boundaryLimit T M c k := by
  have a := actual_run z₂ n
  have j := continuousOn_univ.mp (slice_ct (pressure_ct (z₂.smooth n)) p)
  have x := continuousOn_univ.mp (slice_ct a.cx p)
  have y := continuousOn_univ.mp (slice_ct a.cy p)
  exact (book_cap l e x y (mass_pos _ _) i j).trans
    (mul_le_mul_of_nonneg_left (pressure_bound (frameAt z₂ first n s p)
      ((ps n).speed_bounds s).1 (budget z₂ n s p)) (by positivity))

def rim (k d t s : ℝ) (n : ℕ) (h : ℝ) := ∫ x in t..s,boundary z₂ k d n x h

theorem rim_cap (l : 0<k) (e : 0<d) (o : Strip t s) (i : 0<h) (n : ℕ) :
    |rim z₂ k d t s n h|≤boundaryLimit T M c k := by
  have c₁ := first_ct (boundary_ct z₂ l e n) i
  have t₁ := boundary_cap z₂ l e i n o.start
  have b := (abs_nonneg _).trans t₁
  refine (intervalIntegral.abs_integral_le_integral_abs o.ord).trans ?_
  refine (intervalIntegral.integral_mono_on o.ord
    (ContinuousOn.intervalIntegrable_of_Icc o.ord (c₁.abs.mono o.inc))
    (g:=fun _ => boundaryLimit T M c k) intervalIntegrable_const
    (fun _ w => boundary_cap z₂ l e i n (o.inc w))).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact mul_le_of_le_one_left b (by linarith [o.left,o.right])

end Finite
end Cap

end

/-! ## Finite inequality on a clock interval and a band of scales -/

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

def during (t s : ℝ) (F : ℝ → ℝ → ℝ) (h) := ∫ z in t..s,F z h

theorem during_ct (i : Strip t s)
    (a : ContinuousOn (Function.uncurry F) (unitSeg ×ˢ Ioi 0)) :
    ContinuousOn (during t s F) (Ioi 0) :=
  cint (H:=fun h x => F x h) i.ord (a.comp (continuousOn_snd.prodMk continuousOn_fst)
    fun _ y => ⟨i.inc y.2,y.1⟩)

namespace Finite
variable (z₂ : Cohort ps c)
theorem band (l : 0<k) (e : 0<d) (o : Strip t s) (r₀ : Band a b) (y : b≤1) (n) :
    logInt a b (energy z₂ k d n s)-logInt a b (energy z₂ k d n t)+
    logInt a b (during t s (loss z₂ k d n))-logInt a b (during t s (action z₂ k d n)) ≤
      rim z₂ k d t s n b-rim z₂ k d t s n a+
        (s-t)*(scale (k₁ n)*errorCap T M c k d a) := by
  have c₁ : ContinuousOn (Function.uncurry (derivative z₂ k d n)) (unitSeg ×ˢ Ioi 0) :=
    (actual_run z₂ n).updates l e
  have c₂ := loss_ct z₂ l e n
  have c₃ := action_ct z₂ l e n
  have c₄ := boundary_ct z₂ l e n
  have i₁ := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) o.ord ((r₀.ct c₁).mono o.inc)
  have i₂ := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) o.ord ((r₀.ct c₂).mono o.inc)
  have i₃ := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) o.ord ((r₀.ct c₃).mono o.inc)
  have i₄ := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) o.ord
    ((first_ct c₄ (r₀.pos.trans_le r₀.ord)).mono o.inc)
  have i₅ := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) o.ord ((first_ct c₄ r₀.pos).mono o.inc)
  have t₁ := intervalIntegral.integral_mono_on o.ord ((i₁.add i₂).sub i₃)
    ((i₄.sub i₅).add (intervalIntegrable_const (c:=scale (k₁ n)*errorCap T M c k d a)))
    (fun _ w => band_error z₂ l e r₀ y n (o.inc w))
  simp only [intervalIntegral.integral_sub (i₁.add i₂) i₃,intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_add (i₄.sub i₅) intervalIntegrable_const,
    intervalIntegral.integral_sub i₄ i₅,intervalIntegral.integral_const,smul_eq_mul] at t₁
  have t₂ : (∫ x in t..s,logInt a b (derivative z₂ k d n x))=
      logInt a b (energy z₂ k d n s)-logInt a b (energy z₂ k d n t) :=
    (actual_run z₂ n).increment l e o r₀
  erw [t₂,r₀.swap o.ord (c₂.mono (prod_mono o.inc (Subset.refl _))),
    r₀.swap o.ord (c₃.mono (prod_mono o.inc (Subset.refl _)))] at t₁
  exact t₁
end Finite
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Finite.rim_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Finite.band
