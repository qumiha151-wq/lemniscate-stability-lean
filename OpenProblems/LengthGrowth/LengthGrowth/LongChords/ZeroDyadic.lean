import LengthGrowth.LongChords.ZeroEndpointLimit

/-! # Disappearance of the scale boundary terms -/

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

theorem octave_lower (i : 0<r) {G : ℕ → ℝ → ℝ}
    (p : ∀ n,ContinuousOn (G n) (Ioi 0)) (u : ∀ n h,0<h → 0≤G n h)
    (q : ∀ h ∈ Icc r (2*r),∀ᶠ n in atTop,B<G n h) (t : y<B*log 2) :
    ∀ᶠ n in atTop,y<logInt r (2*r) (G n) := by
  let W (n : ℕ) (h : ℝ) := min B (G n h)
  have m (n) : ContinuousOn (W n) (Ioi 0) := continuousOn_const.inf (p n)
  have v := octave i
  have a : Tendsto (fun n => logInt r (2*r) (W n)) atTop (𝓝 (logInt r (2*r) (fun _ => B))) := by
    simp only [logInt,intervalIntegral.integral_of_le v.ord]
    apply tendsto_integral_of_dominated_convergence (fun _ => |B|/r)
      (fun n => ((intervalIntegrable_iff_integrableOn_Ioc_of_le v.ord).mp
        (v.int (m n))).aestronglyMeasurable) (integrableOn_const measure_Ioc_lt_top.ne)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h z
      have j := i.trans z.1
      rw [Real.norm_eq_abs,abs_div,abs_of_pos j]
      apply le_trans (div_le_div_of_nonneg_left (abs_nonneg _) i z.1.le)
      apply div_le_div_of_nonneg_right _ i.le
      exact abs_le.mpr ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr
        (abs_nonneg B)).trans (u n h j)),(min_le_left ..).trans (le_abs_self B)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h z
    apply tendsto_const_nhds.congr'
    filter_upwards [q h (Ioc_subset_Icc_self z)] with n j
    simp only [W,min_eq_left j.le]
  rw [octave_mass i] at a
  filter_upwards [a.eventually (lt_mem_nhds t)] with n h
  exact h.trans_le (v.mono (m n) (p n) fun _ _ => min_le_right ..)

theorem loss_octave (l : 0<k) (e : 0<d) (a : Limit z₁ τ μ Y₁ Y₂) (o : Strip t s)
    (b : B<(∫ x in t..s,debt k d τ μ Y₁ Y₂ x)*log 2) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ n in atTop,B<logInt r (2*r) (during t s (Finite.loss z₁ k d n)) := by
  obtain ⟨u,v,w⟩ := exists_between ((div_lt_iff₀ log_two).mpr b)
  filter_upwards [short_intervals ((during_limit l e a o).eventually (lt_mem_nhds w)),
    self_mem_nhdsWithin] with r j (i : 0<r)
  apply octave_lower i (fun n => during_ct o (Finite.loss_ct z₁ l e n)) _ _
    ((div_lt_iff₀ log_two).mp v)
  · exact fun n h y => intervalIntegral.integral_nonneg o.ord
      (fun _ z => loss_nn l e y z₁ n (o.inc z))
  exact fun h z => paid_lower l e ((octave i).inc z) a o (j h z)
end Cap

end

/-! ## Bounded boundary terms cannot grow on every small octave -/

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

theorem no_rise {R : ℕ → ℝ → ℝ}
    (u : ∀ n r,0<r → |R n r|≤B)
    (p : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ n in atTop,C≤R n (2*r)-R n r) :
    C≤0 := by
  by_contra! j
  obtain ⟨b,i,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp p
  have y (l : ℕ) (r : ℝ) (a : 0<r) (w : r≤b) :
      ∀ᶠ n in atTop,l*C-B≤R n r := by
    induction l generalizing r with
    | zero =>
      exact Eventually.of_forall fun n => by
        simpa using (abs_le.mp (u n r a)).1
    | succ l ih =>
      have z : ∀ᶠ n in atTop,C≤R n (2*(r/2))-R n (r/2) :=
        v ⟨half_pos a,(half_lt_self a).trans_le w⟩
      filter_upwards [z,ih _ (half_pos a) ((half_lt_self a).le.trans w)] with n x t
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at x
      push_cast
      linarith
  obtain ⟨l,g⟩ := exists_nat_gt ((2*B)/C)
  obtain ⟨n,t⟩ := (y l b i le_rfl).exists
  linarith [(div_lt_iff₀ j).mp g,(abs_le.mp (u n b i)).2]

theorem two_scales {R J L : ℕ → ℝ → ℝ}
    (u : ∀ n r,0<r → |R n r|≤B)
    (p : ∀ r,0<r → 2*r≤1 → ∀ n,J n r+L n r≤R n (2*r)-R n r)
    (a : ∀ r,0<r → Tendsto (fun n => J n r) atTop (𝓝 (f r)))
    (b : Tendsto f (𝓝[>] 0) (𝓝 x))
    (g : ∀ w,y>w → ∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ n in atTop,w<L n r) :
    x+y≤0 := by
  by_contra! i
  have h : -x<y := by linarith
  obtain ⟨w,w₁,w₂⟩ := exists_between h
  obtain ⟨z,z₁,z₂⟩ := exists_between (show 0<x+w by linarith)
  apply z₁.not_ge
  apply no_rise u
  filter_upwards [g w w₂,b.eventually (lt_mem_nhds (show z-w<x by linarith)),
    Ioo_mem_nhdsGT (half_pos zero_lt_one)] with r t e v
  have h₁ := a r v.1
  filter_upwards [t,h₁.eventually (lt_mem_nhds e)] with n t₁ t₂
  exact le_trans (by linarith : z≤J n r+L n r) (p r v.1 (by linarith [v.2]) n)
end Cap

end

/-! ## Reduction of the smoothed inequality to the return integral -/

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

theorem from_return (l : 0<k) (e : 0<d) (a : Limit z₁ τ μ Y₁ Y₂) (o : Strip t s)
    (w : Tendsto (fun r => logInt r (2*r) (during t s (regular k d τ μ Y₁ Y₂)))
      (𝓝[>] 0) (𝓝 (u*log 2))) :
    readAt k d μ Y₁ Y₂ s+(∫ x in t..s,debt k d τ μ Y₁ Y₂ x)-u≤
      readAt k d μ Y₁ Y₂ t := by
  let J := fun n r => logInt r (2*r) (Finite.energy z₁ k d n s)-
    logInt r (2*r) (Finite.energy z₁ k d n t)-
    logInt r (2*r) (during t s (Finite.action z₁ k d n))-
    (s-t)*(scale (k₁ n)*Finite.errorCap T M c k d r)
  let L := fun n r => logInt r (2*r) (during t s (Finite.loss z₁ k d n))
  let f := fun r => logInt r (2*r) (limitScore k d μ Y₁ Y₂ s)-
    logInt r (2*r) (limitScore k d μ Y₁ Y₂ t)-
    logInt r (2*r) (during t s (regular k d τ μ Y₁ Y₂))
  have h (r) (i : 0<r) : Tendsto (fun n => J n r) atTop (𝓝 (f r)) := by
    have v := (((score_band l o.stop (octave i) a d).sub
      (score_band l o.start (octave i) a d)).sub (work_band l e o (octave i) a)).sub
        ((z₁.little.mul_const (Finite.errorCap T M c k d r)).const_mul (s-t))
    simpa only [zero_mul,mul_zero,sub_zero] using v
  have t₁ (r) (i : 0<r) (y : 2*r≤1) (n : ℕ) : J n r+L n r≤
      Finite.rim z₁ k d t s n (2*r)-Finite.rim z₁ k d t s n r := by
    unfold J L
    linarith only [Finite.band z₁ l e o (octave i) y n]
  have j := two_scales (fun n r i => Finite.rim_cap z₁ l e o i n) t₁ h
    (((ends l a o.stop d).sub (ends l a o.start d)).sub w)
    (y:=(∫ x in t..s,debt k d τ μ Y₁ Y₂ x)*log 2) (fun _ => loss_octave l e a o)
  apply le_of_mul_le_mul_right _ log_two
  linarith only [j]
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.loss_octave
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.two_scales
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.from_return
