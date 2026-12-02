import SolitonClassification.ComplexTurnModes

noncomputable section
open Complex Set
namespace ClosedSimilarity.ComplexStress

private theorem factor_cancel_bound {j : ℂ} {θ g : ℂ → ℂ} {S : Set ℂ}
    (he : NormBoundOn (tangentFactor (-j) θ) S)
    (hp : NormBoundOn (fun z => tangentFactor j θ z * g z) S) : NormBoundOn g S := by
  apply (hp.mul he).of_eqOn
  intro z _
  change g z = (tangentFactor j θ z * g z) * tangentFactor (-j) θ z
  rw [mul_right_comm, factor_mul_opposite,one_mul]

private theorem linear_pair {g h : ℂ → ℂ} {S : Set ℂ} (hg : NormBoundOn g S)
    (hh : NormBoundOn h S) (u v : ℂ) : NormBoundOn (fun z => u*g z + v*h z) S :=
  ((normBoundOn_const u S).mul hg).add ((normBoundOn_const v S).mul hh)

private theorem recover_stress {Y : ℂ → State} {S : Set ℂ}
    (pos : NormBoundOn (stressMode I Y) S) (neg : NormBoundOn (stressMode (-I) Y) S) :
    NormBoundOn (fun z => Y z 2) S ∧ NormBoundOn (fun z => Y z 3) S := by
  constructor
  · apply (linear_pair pos neg (1/2) (1/2)).of_eqOn
    intro z _
    dsimp [stressMode]
    ring
  · apply (linear_pair pos neg (-I/2) (I/2)).of_eqOn
    intro z _
    dsimp [stressMode]
    linear_combination (Y z 3) * Complex.I_sq

private theorem recover_curvature {Y : ℂ → State} {S : Set ℂ}
    (pos : NormBoundOn (curvatureMode I Y) S) (neg : NormBoundOn (curvatureMode (-I) Y) S) :
    NormBoundOn (fun z => Y z 0) S ∧ NormBoundOn (fun z => Y z 1) S := by
  have sq : NormBoundOn (fun z => (Y z 0)^2) S := by
    apply (linear_pair pos neg (-I) I).of_eqOn
    intro z _
    dsimp [curvatureMode]
    linear_combination (Y z 0)^2 * Complex.I_sq
  constructor
  · obtain ⟨A,ha,cap⟩:=sq
    refine ⟨1+A,by positivity,fun z hz => ?_⟩
    have h:=cap z hz
    rw [norm_pow] at h
    nlinarith [sq_nonneg (‖Y z 0‖-1)]
  · apply (linear_pair pos neg (1/2) (1/2)).of_eqOn
    intro z _
    dsimp [curvatureMode]
    ring

/-- On any bounded convex approach set, bounded height of the complex
turning angle bounds all four stress coordinates.  The set need not have
interior and can omit its limiting endpoint. -/
theorem state_bound_of_finite_turn {a b c : ℂ} {Y : ℂ → State} {θ : ℂ → ℂ}
    {S : Set ℂ} {D B : ℝ} (cv : Convex ℝ S) (hc : c∈S) (dist : ∀z∈S, ‖z-c‖≤D)
    (dy : ∀z∈S, HasDerivAt Y (field a b (Y z)) z)
    (dt : ∀z∈S, HasDerivAt θ (Y z 0) z) (cap : ∀z∈S, |(θ z).im|≤B) :
    ∃M : ℝ, 0≤M ∧ ∀z∈S, ‖Y z‖≤M := by
  have tp : NormBoundOn (tangentFactor I θ) S := by
    refine ⟨Real.exp B,(Real.exp_pos _).le,fun z hz => ?_⟩
    rw [tangentFactor,Complex.norm_exp,Real.exp_le_exp]
    simpa using (abs_le.mp (cap z hz)).1 |> (fun h => neg_le.mpr h)
  have tn : NormBoundOn (tangentFactor (-I) θ) S := by
    refine ⟨Real.exp B,(Real.exp_pos _).le,fun z hz => ?_⟩
    rw [tangentFactor,Complex.norm_exp,Real.exp_le_exp]
    simpa using (abs_le.mp (cap z hz)).2
  have negSq : (-I)^2 = -1 := by simp
  have sb (j : ℂ) (hj : j^2 = -1) (ep : NormBoundOn (tangentFactor j θ) S)
      (en : NormBoundOn (tangentFactor (-j) θ) S) : NormBoundOn (stressMode j Y) S := by
    apply factor_cancel_bound en
    apply normBoundOn_of_derivative cv hc dist (fun z hz =>
      (turn_mode_derivatives hj (dy z hz) (dt z hz)).1)
    exact ep.mul (normBoundOn_const (-b+j*a) S)
  obtain ⟨sf,sh⟩:=recover_stress (sb I Complex.I_sq tp tn) (sb (-I) negSq tn (by simpa using tp))
  have kb (j : ℂ) (hj : j^2 = -1) (ep : NormBoundOn (tangentFactor j θ) S)
      (en : NormBoundOn (tangentFactor (-j) θ) S) : NormBoundOn (curvatureMode j Y) S := by
    apply factor_cancel_bound (j := -j) (by simpa using ep)
    apply normBoundOn_of_derivative cv hc dist (fun z hz =>
      (turn_mode_derivatives hj (dy z hz) (dt z hz)).2)
    exact en.mul sf
  obtain ⟨sk,sv⟩:=recover_curvature (kb I Complex.I_sq tp tn) (kb (-I) negSq tn (by simpa using tp))
  obtain ⟨K,hK,k⟩:=sk
  obtain ⟨V,hV,v⟩:=sv
  obtain ⟨F,hF,f⟩:=sf
  obtain ⟨H,hH,h⟩:=sh
  refine ⟨K+V+F+H,by positivity,fun z hz => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i <;> first | exact (k z hz).trans (by linarith) | exact (v z hz).trans (by linarith) |
    exact (f z hz).trans (by linarith) | exact (h z hz).trans (by linarith)

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.state_bound_of_finite_turn
