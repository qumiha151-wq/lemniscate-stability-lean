import PhaseHullFlow.AngularApproximation

/-! # Transfer of angle oscillation to the physical tangent -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

def actual (z : Slice P) (x : ℝ) : ℂ := ⟨z.x x,z.y x⟩
def turned (θ : ℝ) : ℂ := ⟨cos θ,sin θ⟩

theorem chord_sq (x y : ℂ) :
    dist x y^2=(x.re-y.re)^2+(x.im-y.im)^2 := by
  rw [dist_eq_norm,Complex.sq_norm]
  exact (Complex.normSq_apply _).trans (by simp only [Complex.sub_re,Complex.sub_im,sq])

theorem actual_ct (z : Slice P) : ContinuousOn (actual z) (Icc 0 P) := by
  rw [←uIcc_of_le z.period.le]
  have j : actual z=(fun x => (z.x x:ℂ)+(z.y x:ℂ)*Complex.I) := by
    funext x
    exact (Complex.re_add_im (actual z x)).symm
  rw [j]
  exact (Complex.continuous_ofReal.comp_continuousOn z.ax.cont).add
    ((Complex.continuous_ofReal.comp_continuousOn z.ay.cont).mul continuousOn_const)

theorem turned_dist (x y : ℝ) : dist (turned x) (turned y)≤|x-y| := by
  rw [←sq_le_sq₀ dist_nonneg (abs_nonneg _),chord_sq,sq_abs]
  change (cos x-cos y)^2+(sin x-sin y)^2≤_
  have a := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=(x-y)/2)) 2
  rw [sq_abs,sq_abs] at a
  have b := Real.cos_two_mul' ((x-y)/2)
  rw [show 2*((x-y)/2)=x-y by ring,cos_sub] at b
  linarith only [a,b,sin_sq_add_cos_sq x,sin_sq_add_cos_sq y,sin_sq_add_cos_sq ((x-y)/2)]

theorem angular_dist (z : Slice P) (g : ℝ → ℝ) (x : ℝ) :
    dist (actual z x) (turned (g x))^2=2*loss z g x := by
  rw [chord_sq]
  exact deviation (z.unit x) _
end Relative
end Angular

end

/-! ## A point close to the comparison angle in each prescribed interval -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem near_point (z : Slice P) (l : Lens P R g F)
    (i : 0≤a) (k : a<b) (j : b≤P) (p : 0<ε)
    (m : (∫ x in 0..P,loss z g x)<ε^2/2*(b-a)) :
    ∃ x∈Icc a b,dist (actual z x) (turned (g x))<ε := by
  by_contra! h
  have d := (l.acQ z).continuousOn
  have e : (∫ _ in a..b,ε^2/2) ≤ ∫ x in 0..P,loss z g x := by
    refine le_trans ?_ (intervalIntegral.integral_mono_interval i k.le j
      (Eventually.of_forall fun x => (bounds (z.unit x) (g x)).1) d.intervalIntegrable)
    have r : uIcc a b ⊆ uIcc 0 P := by
      rw [uIcc_of_le k.le,uIcc_of_le z.period.le]
      exact Icc_subset_Icc i j
    apply intervalIntegral.integral_mono_on k.le intervalIntegrable_const
      (d.mono r).intervalIntegrable
    intro x v
    have y := pow_le_pow_left₀ p.le (h x v) 2
    rw [angular_dist] at y
    linarith only [y]
  rw [intervalIntegral.integral_const,smul_eq_mul] at e
  linarith only [m,e]
end Relative
end Angular

end

/-! ## Passing the spatial modulus to the actual direction -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem Track.modulus (run : Track a b β α Λ R G D N S X Y) (plan : Plan P α Λ R)
    (i : s∈G) (j : t∈G) (z : 0≤s) (o : s≤t) (u : plan.state t f)
    (m : Matches (S t) f) (l : ∀ g,plan.state s g → Osc P h L g)
    (v : x∈Icc 0 P) (w : y∈Icc 0 P) (k : x<y) (d : y-x≤2*h) :
    dist (actual (S s) x) (actual (S s) y) ≤ L := by
  apply closed_at_zero (k:=4)
  intro ε e
  obtain ⟨δ,p,b₀⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (actual_ct (S s))) ε e
  let r := min (δ/2) (y-x)
  have r₀ : 0<r := lt_min (by positivity) (sub_pos.mpr k)
  have w₀ : r<δ := (min_le_left _ _).trans_lt (by linarith only [p])
  have r₁ : r≤y-x := min_le_right _ _
  have a₀ := run.band s i
  have p₁ := a₀.pos
  obtain ⟨g,a₁,a₂⟩ := run.approx plan i j z o u m (show 0<ε^2/2*r/R by positivity)
  have c := plan.lens a₁
  have q := c.coercive a₀
  have y₁ := (lt_div_iff₀ p₁).mp a₂
  have a₃ := lt_of_le_of_lt q (by rw [mul_comm];exact y₁)
  obtain ⟨x₁,b₁,t₁⟩ := near_point (S s) c v.1 (show x<x+r by linarith only [r₀])
    (by linarith only [r₁,w.2]) e (by rw [add_sub_cancel_left];exact a₃)
  obtain ⟨x₂,b₂,t₂⟩ := near_point (S s) c (show 0≤y-r by linarith only [r₁,v.1])
    (by linarith only [r₀]) w.2 e (by rw [sub_sub_cancel];exact a₃)
  have l₁ : x₁∈Icc 0 P := ⟨v.1.trans b₁.1,by linarith only [w.2,b₁.2,r₁]⟩
  have l₂ : x₂∈Icc 0 P := ⟨by linarith only [v.1,b₂.1,r₁],b₂.2.trans w.2⟩
  have g₁ := b₀ x v x₁ l₁ (by rw [Real.dist_eq,abs_lt];constructor <;> linarith only [w₀,b₁.1,b₁.2,p])
  have g₂ := b₀ x₂ l₂ y w (by rw [Real.dist_eq,abs_lt];constructor <;> linarith only [w₀,b₂.1,b₂.2,p])
  have y₂ := (turned_dist _ _).trans (l g a₁ x₁ l₁ x₂ l₂ (by
    rw [abs_le];constructor <;> linarith only [d,r₁,b₁.1,b₁.2,b₂.1,b₂.2]))
  rw [dist_comm] at t₂
  let A := actual (S s)
  linarith only [g₁,g₂,t₁,t₂,y₂,dist_triangle (A x) (A x₁) (A y),
    dist_triangle (A x₁) (turned (g x₁)) (A y),dist_triangle (turned (g x₁)) (turned (g x₂)) (A y),
    dist_triangle (turned (g x₂)) (A x₂) (A y)]
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.turned_dist
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.near_point
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.modulus
