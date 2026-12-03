import SolitonClassification.MeanCurvatureBarrier

noncomputable section
namespace ClosedSimilarity.MeanCurvatureBarrier.Moments

def lower : ℝ := 43313/50000
def variance : ℝ := 142/125
def upper : ℝ := variance/lower
def third : ℝ := variance*(upper-lower)
def noise : ℝ := variance-1/variance-third^2
def height (x s : ℝ) := x/variance+third+s*Real.sqrt noise

/-- An explicit positive probability average on four atoms. -/
def average (f : ℝ→ℝ→ℝ) : ℝ :=
  (upper*(f (-lower) (height (-lower) 1)+f (-lower) (height (-lower) (-1)))+
    lower*(f upper (height upper 1)+f upper (height upper (-1))))/(2*(upper+lower))

theorem noise_pos : 0<noise := by norm_num [noise,third,variance,upper,lower]

theorem supported {f : ℝ→ℝ→ℝ} (hf : ∀x y,-(43313/50000)≤x → 0≤f x y) : 0≤average f := by
  have hl : 0≤lower := by norm_num [lower]
  have hu : 0≤upper := by norm_num [upper,variance,lower]
  have hp : -(43313/50000)≤upper := by linarith
  unfold average
  apply div_nonneg _ (by positivity)
  exact add_nonneg (mul_nonneg hu (add_nonneg (hf _ _ le_rfl) (hf _ _ le_rfl)))
    (mul_nonneg hl (add_nonneg (hf _ _ hp) (hf _ _ hp)))

/-- The four atoms satisfy exactly the normalized zero mean, variance, mixed
moment and third moment required by the three stress identities. -/
theorem four_point_moments :
    average (fun _ _=>1)=1 ∧ average (fun x _=>x)=0 ∧
    average (fun x _=>x^2)=variance ∧ average (fun _ y=>y^2)=variance ∧
    average (fun x y=>x*y)=1 ∧ average (fun _ y=>y)=third ∧
    average (fun x _=>x^3)=third := by
  have sq:=Real.sq_sqrt noise_pos.le
  generalize he : Real.sqrt noise=z at sq ⊢
  unfold average height
  rw [he]
  norm_num [noise,third,upper,lower,variance] at sq ⊢
  constructor
  · linear_combination sq
  · constructor <;> ring

#print axioms four_point_moments
end ClosedSimilarity.MeanCurvatureBarrier.Moments
