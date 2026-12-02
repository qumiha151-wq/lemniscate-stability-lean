import SolitonClassification.StripPositiveWidth

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open ComplexStress

/-- The vertical half-open radius starting on the real axis. -/
def upperVertical (t R : ℝ) : Set ℂ := {z | z.re = t ∧ 0 ≤ z.im ∧ z.im < R}

theorem upperVertical_convex (t R : ℝ) : Convex ℝ (upperVertical t R) := by
  have eq : upperVertical t R = (reCLM ⁻¹' ({t} : Set ℝ)) ∩ (imCLM ⁻¹' Ico 0 R) := by
    ext z
    rfl
  rw [eq]
  exact ((convex_singleton t : Convex ℝ ({t} : Set ℝ)).linear_preimage reCLM.toLinearMap).inter
    ((convex_Ico (0 : ℝ) R).linear_preimage imCLM.toLinearMap)

theorem upperVertical_center (t : ℝ) {R : ℝ} (hp : 0 < R) : (t : ℂ) ∈ upperVertical t R :=
  ⟨rfl,le_rfl,hp⟩

theorem upperVertical_norm_eq (t R : ℝ) (z : ℂ) (hz : z ∈ upperVertical t R) :
    ‖z-(t:ℂ)‖ = z.im := by
  have eq : z-(t:ℂ) = (z.im:ℂ)*I := by
    apply Complex.ext <;> simp [hz.1]
  rw [eq,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg hz.2.1]

theorem upperVertical_subset_ball (t R : ℝ) : upperVertical t R ⊆ ball (t:ℂ) R := by
  intro z hz
  rw [mem_ball,dist_eq_norm,upperVertical_norm_eq t R z hz]
  exact hz.2.2

theorem upperVertical_norm_sub (t R : ℝ) (z : ℂ) (hz : z ∈ upperVertical t R) :
    ‖z-(t:ℂ)‖ ≤ R := (upperVertical_norm_eq t R z hz).le.trans hz.2.2.le

theorem upperVertical_subset_strip (t R : ℝ) : upperVertical t R ⊆ strip R := by
  intro z hz
  change |z.im| < R
  rw [abs_of_nonneg hz.2.1]
  exact hz.2.2

/-- A new stress disk centered at an interior point gives a compatible
holomorphic germ at every strip boundary point that it reaches. -/
theorem holomorphic_germ_of_stress_chart {a b : ℂ} {Y Z : ℂ → State} {f : ℂ → ℂ}
    {c x w : ℂ} {R d : ℝ} (sol : Solves a b Y (ball c R))
    (trace : EqOn (fun z => Y z 0) f (ball c R)) (hol : AnalyticOnNhd ℂ f (strip R))
    (newSol : Solves a b Z (ball x d)) (same : Z x = Y x)
    (xOld : x ∈ ball c R) (xStrip : x ∈ strip R) (dp : 0 < d) (reaches : w ∈ ball x d) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ g =ᶠ[𝓝[strip R] w] f := by
  let g := fun z => Z z 0
  have an : AnalyticOnNhd ℂ g (ball x d) := fun z hz =>
    (analyticAt_pi_iff.mp (newSol.analytic z hz)) 0
  have eq := newSol.overlap sol isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
    (mem_ball_self dp) xOld same
  have germ : g =ᶠ[𝓝 x] f := by
    have inBoth : ∀ᶠ z in 𝓝 x, z ∈ ball x d ∩ ball c R :=
      (isOpen_ball.inter isOpen_ball).mem_nhds ⟨mem_ball_self dp,xOld⟩
    exact inBoth.mono (fun z hz => (congrFun (eq hz) (0 : Fin 4)).trans (trace hz.2))
  have agree : EqOn g f (ball x d ∩ strip R) :=
    (an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq (hol.mono inter_subset_right)
      (((convex_ball x d).inter (strip_convex R)).isPreconnected) ⟨mem_ball_self dp,xStrip⟩ germ
  have near : ∀ᶠ z in 𝓝[strip R] w, z ∈ ball x d :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ball.mem_nhds reaches)
  exact ⟨g,an w reaches,(near.and eventually_mem_nhdsWithin).mono (fun _ hz => agree hz)⟩

theorem holomorphic_germ_of_bounded_vertical_state {a b : ℂ} {Y : ℂ → State} {f : ℂ → ℂ}
    {R : ℝ} (hp : 0 < R) (t : ℝ) (sol : Solves a b Y (ball (t:ℂ) R))
    (trace : EqOn (fun z => Y z 0) f (ball (t:ℂ) R)) (hol : AnalyticOnNhd ℂ f (strip R))
    (bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ upperVertical t R, ‖Y z‖ ≤ B) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (⟨t,R⟩:ℂ) ∧ g =ᶠ[𝓝[strip R] (⟨t,R⟩:ℂ)] f := by
  obtain ⟨B,hB,cap⟩ := bound
  obtain ⟨d,dp,charts⟩ := stress_uniform_existence a b B hB
  let q := min R d / 2
  have qp : 0 < q := half_pos (lt_min hp dp)
  have qR : q < R := by dsimp [q]; linarith [min_le_left R d]
  have qd : q < d := by dsimp [q]; linarith [min_le_right R d]
  let x : ℂ := ⟨t,R-q⟩
  have inc : x ∈ upperVertical t R := ⟨rfl,by change 0 ≤ R-q; linarith,
    by change R-q < R; linarith⟩
  obtain ⟨Z,same,newSol⟩ := charts x (Y x) (cap x inc)
  apply holomorphic_germ_of_stress_chart sol trace hol newSol same
    (upperVertical_subset_ball t R inc) (upperVertical_subset_strip t R inc) dp
  have diff : (⟨t,R⟩:ℂ)-x = (q:ℂ)*I := by
    apply Complex.ext <;> simp [x]
  rw [mem_ball,dist_eq_norm,diff,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos qp]
  exact qd

/-- At an obstructed point the full state escapes every bounded set along
every approach from the common domain of the disk and the curvature strip. -/
theorem norm_state_tendsto_atTop_of_no_germ {a b c w : ℂ} {R : ℝ} {Y : ℂ → State} {f : ℂ → ℂ}
    (sol : Solves a b Y (ball c R)) (trace : EqOn (fun z => Y z 0) f (ball c R))
    (hol : AnalyticOnNhd ℂ f (strip R))
    (bad : ¬∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ g =ᶠ[𝓝[strip R] w] f) :
    Tendsto (fun z => ‖Y z‖) (𝓝[ball c R ∩ strip R] w) atTop := by
  apply Filter.tendsto_atTop.2
  intro A
  let B := max 0 A
  obtain ⟨d,dp,charts⟩ := stress_uniform_existence a b B (le_max_left 0 A)
  have near : ∀ᶠ z in 𝓝[ball c R ∩ strip R] w, z ∈ ball w d :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds w dp)
  filter_upwards [near,eventually_mem_nhdsWithin] with z hz inc
  by_contra! small
  obtain ⟨Z,same,newSol⟩ := charts z (Y z) (small.le.trans (le_max_right 0 A))
  exact bad (holomorphic_germ_of_stress_chart sol trace hol newSol same inc.1 inc.2 dp
    (by simpa only [mem_ball,dist_comm w z] using hz))

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.holomorphic_germ_of_bounded_vertical_state
#print axioms ClosedSimilarity.CurvatureStrip.norm_state_tendsto_atTop_of_no_germ
