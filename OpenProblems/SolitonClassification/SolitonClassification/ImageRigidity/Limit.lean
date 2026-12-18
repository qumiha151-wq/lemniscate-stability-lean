import SolitonClassification.ImageRigidity.Current
import SolitonClassification.ImageRigidity.Stress

/-! # Limit sets of path families with bounded speed -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.HillReturn
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.ImageRigidity

open Metric

/-- A decreasing constraint on complete paths in a fixed compact set.
Only a common speed bound is needed to pass first derivatives to the
set of all limit points. -/
structure Family (E : Type) [NormedAddCommGroup E] where
  paths : ℝ → Set (ℝ → E)
  mono : Monotone paths
  range : Set E
  compact : IsCompact range
  bounded : ∀ {δ γ}, γ ∈ paths δ → ∀ t, γ t ∈ range
  speed : ∃ C : ℝ, 0 < C ∧ ∀ {δ γ}, γ ∈ paths δ →
    ∀ s t : ℝ, s ≤ t → dist (γ t) (γ s) ≤ C*(t-s)

namespace Family
variable {E : Type} [NormedAddCommGroup E] (F : Family E)

def limit (x : E) := ∀ δ : ℝ, 0 < δ → ∀ V ∈ 𝓝 x, ∃ γ ∈ F.paths δ, ∃ t, γ t ∈ V

def vanishes (f : E → ℝ) := ∀ x, F.limit x → f x = 0

def localized (A U : Set E) :=
  ∃ δ > 0, ∀ ⦃γ⦄, γ ∈ F.paths δ → ∀ t, γ t ∈ A → γ t ∈ U

theorem transfer {U : Set E} (k : ∀ x, F.limit x → U ∈ 𝓝 x) :
    ∃ δ > 0, ∀ ⦃γ⦄, γ ∈ F.paths δ → ∀ t, γ t ∈ U := by
  have q : F.localized F.range U := by
    apply F.compact.induction_on (p:=fun A => F.localized A U)
    · exact ⟨1,one_pos,fun _ _ _ h => False.elim h⟩
    · rintro A B l ⟨δ,d,s⟩
      exact ⟨δ,d,fun _ e t h => s e t (l h)⟩
    · rintro A B ⟨δ,d,s⟩ ⟨ε,e,u⟩
      refine ⟨min δ ε,lt_min d e,fun γ h t m => ?_⟩
      rcases m with a|a
      · exact s (F.mono (min_le_left _ _) h) t a
      · exact u (F.mono (min_le_right _ _) h) t a
    intro x _
    by_cases h : F.limit x
    · exact ⟨U,mem_nhdsWithin_of_mem_nhds (k x h),1,one_pos,fun _ _ _ m => m⟩
    unfold limit at h
    push Not at h
    obtain ⟨δ,d,V,v,w⟩ := h
    exact ⟨V,mem_nhdsWithin_of_mem_nhds v,δ,d,fun γ p t a => False.elim (w γ p t a)⟩
  obtain ⟨δ,d,r⟩ := q
  exact ⟨δ,d,fun _ p t => r p t (F.bounded p t)⟩

theorem uniform {f : E → ℝ} (z : F.vanishes f) (c : Continuous f) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ ⦃γ⦄, γ ∈ F.paths δ → ∀ t, |f (γ t)| < ε := by
  apply F.transfer (U:={x | |f x| < ε})
  intro x h
  exact (isOpen_lt c.abs continuous_const).mem_nhds (show |f x| < ε by rw [z x h,abs_zero]; exact p)

theorem closed {S : Set E} (c : IsClosed S) (q : ∀ {δ γ}, γ ∈ F.paths δ → ∀ t, γ t ∈ S)
    (x) (h : F.limit x) : x ∈ S := by
  by_contra a
  obtain ⟨γ,g,t,w⟩ := h 1 one_pos Sᶜ (c.isOpen_compl.mem_nhds a)
  exact w (q g t)

end Family

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

namespace Family
open Metric
variable {E : Type} [NormedAddCommGroup E] (F : Family E)

/-- Uniformly small observations pass to the limiting set. -/
theorem limit_zero {f : E → ℝ} (c : Continuous f)
    (k : ∀ {δ γ}, γ ∈ F.paths δ → ∀ s, |f (γ s)| ≤ δ) : F.vanishes f := by
  intro x h
  by_contra n
  have p := abs_pos.mpr n
  have j := (isOpen_lt continuous_const c.abs).mem_nhds
    (show |f x|/2 < |f x| by linarith)
  obtain ⟨γ,g,t,w⟩ := h (|f x|/2) (by linarith) _ j
  exact (k g t).not_gt w

/-- A vanishing observation has vanishing derivative along the path family.
This only requires continuity of both observations. -/
theorem derivative {f g : E → ℝ} (z : F.vanishes f) (c : Continuous f) (u : Continuous g)
    (d : ∀ {δ γ}, γ ∈ F.paths δ → ∀ t, HasDerivAt (fun s => f (γ s)) (g (γ t)) t) :
    F.vanishes g := by
  intro x h
  by_contra n
  let a := |g x|/2
  have p : 0 < a := half_pos (abs_pos.mpr n)
  have j : {y | a < |g y|} ∈ 𝓝 x :=
    (isOpen_lt continuous_const u.abs).mem_nhds (show a < |g x| from half_lt_self (abs_pos.mpr n))
  obtain ⟨r,rp,w⟩ := Metric.mem_nhds_iff.mp j
  obtain ⟨C,cp,b⟩ := F.speed
  let l := r/2/C
  have lp : 0 < l := by unfold l; positivity
  have lb : C*l = r/2 := by unfold l;field_simp
  obtain ⟨δ,dp,m⟩ := F.uniform z c (show 0 < a*l/2 by positivity)
  obtain ⟨γ,y,s,hs⟩ := h δ dp (ball x (r/2)) (ball_mem_nhds x (by positivity))
  obtain ⟨t,ht,eq⟩ := secant (d y) (show s < s+l by linarith)
  have loc : dist (γ t) x < r := by
    apply lt_of_le_of_lt (dist_triangle _ (γ s) _)
    linarith [b y s t ht.1.le,mem_ball.mp hs,mul_lt_mul_of_pos_left ht.2 cp]
  have lq := mul_lt_mul_of_pos_right (show a < |g (γ t)| from w (mem_ball.mpr loc)) lp
  have le := abs_sub (f (γ (s+l))) (f (γ s))
  rw [eq,abs_mul,show s+l-s=l by ring,abs_of_pos lp] at le
  linarith [m y s,m y (s+l)]

end Family

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve
abbrev Jet := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ

def sample (c : Curve) (b s : ℝ) : Jet :=
  ((c.x s,c.y s),(c.A s,c.B s),(c.k s,c.v s),b)

namespace Jet
def x (z : Jet) := z.1.1
def y (z : Jet) := z.1.2
def A (z : Jet) := z.2.1.1
def B (z : Jet) := z.2.1.2
def k (z : Jet) := z.2.2.1.1
def v (z : Jet) := z.2.2.1.2
def pitch (z : Jet) := z.2.2.2
def P (z : Jet) := -x z*B z+y z*A z
def Q (z : Jet) := x z*A z+y z*B z
def R (z : Jet) := x z^2+y z^2
def accel (z : Jet) := -k z^3/2-15/8*(P z+pitch z*Q z)
def field (z : Jet) : Jet := ((A z,B z),(-k z*B z,k z*A z),(v z,accel z),0)

@[fun_prop] theorem x_cont : Continuous x := by unfold x;fun_prop
@[fun_prop] theorem y_cont : Continuous y := by unfold y;fun_prop
@[fun_prop] theorem A_cont : Continuous A := by unfold A;fun_prop
@[fun_prop] theorem B_cont : Continuous B := by unfold B;fun_prop
@[fun_prop] theorem k_cont : Continuous k := by unfold k;fun_prop
@[fun_prop] theorem v_cont : Continuous v := by unfold v;fun_prop
@[fun_prop] theorem pitch_cont : Continuous pitch := by unfold pitch;fun_prop
@[fun_prop] theorem P_cont : Continuous P := by unfold P;fun_prop
@[fun_prop] theorem Q_cont : Continuous Q := by unfold Q;fun_prop
@[fun_prop] theorem R_cont : Continuous R := by unfold R;fun_prop
@[fun_prop] theorem accel_cont : Continuous accel := by unfold accel;fun_prop
@[fun_prop] theorem field_cont : Continuous field := by unfold field;fun_prop

variable {c : Curve} {b : ℝ}
theorem sample_deriv (h : c.Profile b) (s) :
    HasDerivAt (sample c b) (field (sample c b s)) s :=
  ((h.dx s).prodMk (h.dy s)).prodMk (((h.dA s).prodMk (h.dB s)).prodMk
    (((h.dk s).prodMk (h.equation s)).prodMk (hasDerivAt_const s b)))

def tol : ℝ := 1/1000000
def bound : ℝ := 10^18

theorem in_ball (h : c.Profile b) (p : c.closes) (m : confined c tol) (s) :
    ‖sample c b s‖ ≤ bound := by
  have j := disk m (by unfold tol;norm_num)
  have e := bounded_rotation h m p
  have u : ∀ t, radius c t ≤ 2^2 := fun t => by linarith [j t]
  obtain ⟨a,r⟩ := square_le (x:=c.x s) (y:=c.y s) (u s) zero_le_two
  obtain ⟨d,f⟩ := unit_le h s
  obtain ⟨w,l⟩ := jet_bounds h p one_le_two u s
  have g : 2*(1+|b|) ≤ 2*(1+1000000) := by linarith
  have y := pow_le_pow_left₀ (by linarith [abs_nonneg b]) g 2
  have q : |c.k s| ≤ bound := by
    unfold bound
    nlinarith [sq_abs (c.k s)]
  simp only [sample,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  unfold bound at *
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨q,by linarith⟩,by linarith⟩
end Jet

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

namespace Jet
open Metric

def paths (δ : ℝ) : Set (ℝ → Jet) :=
  {γ | ∃ (c : Curve) (b : ℝ), c.Profile b ∧ c.closes ∧ confined c tol ∧
    confined c δ ∧ γ = sample c b}

theorem covered {δ γ} (h : γ ∈ paths δ) (s) : γ s ∈ closedBall (0:Jet) bound := by
  obtain ⟨c,b,u,p,m,_,rfl⟩ := h
  rw [mem_closedBall,dist_zero_right]
  exact in_ball u p m s

theorem speed_bound : ∃ C : ℝ, 0 < C ∧ ∀ {δ γ}, γ ∈ paths δ →
    ∀ s t : ℝ, s ≤ t → dist (γ t) (γ s) ≤ C*(t-s) := by
  obtain ⟨M,a⟩ := (isCompact_closedBall (0:Jet) bound).exists_bound_of_continuousOn field_cont.continuousOn
  refine ⟨max 1 M,lt_max_of_lt_left one_pos,?_⟩
  intro δ γ e s t r
  have z (x) := (a _ (covered e x)).trans (le_max_right 1 M)
  obtain ⟨c,b,u,_,_,_,rfl⟩ := e
  rw [dist_eq_norm]
  exact norm_image_sub_le_of_norm_deriv_le_segment' (a:=s) (b:=t)
    (fun x _ => (sample_deriv u x).hasDerivWithinAt) (fun x _ => z x) t (right_mem_Icc.mpr r)

def family : Family Jet where
  paths := paths
  mono := by
    rintro δ ε a γ ⟨c,b,h,p,m,k,rfl⟩
    exact ⟨c,b,h,p,m,fun s => (k s).trans a,rfl⟩
  range := closedBall 0 bound
  compact := isCompact_closedBall _ _
  bounded := covered
  speed := speed_bound

def Exact (z) := family.limit z
def ZeroOn (f) := family.vanishes f

theorem exact_unit {z} (a : Exact z) : A z^2+B z^2 = 1 := by
  apply family.closed (S:={w | A w^2+B w^2=1}) (isClosed_eq (by fun_prop) continuous_const) _ z a
  rintro δ γ ⟨c,b,h,_,_,_,rfl⟩ s
  exact h.unit s

theorem descend {f g : Jet → ℝ} (u : ZeroOn f) (d : Continuous f) (e : Continuous g)
    (t : ∀ {c : Curve} {b}, c.Profile b → ∀ s,
      HasDerivAt (fun x => f (sample c b x)) (g (sample c b s)) s) :
    ZeroOn g := by
  apply family.derivative u d e
  rintro δ γ ⟨c,b,h,_,_,_,rfl⟩
  exact t h

end Jet

end ClosedSimilarity.ImageRigidity

#print axioms ClosedSimilarity.ImageRigidity.Family.transfer
#print axioms ClosedSimilarity.ImageRigidity.Family.uniform
#print axioms ClosedSimilarity.ImageRigidity.Family.derivative
#print axioms ClosedSimilarity.ImageRigidity.Jet.in_ball
#print axioms ClosedSimilarity.ImageRigidity.Jet.sample_deriv
#print axioms ClosedSimilarity.ImageRigidity.Jet.descend
