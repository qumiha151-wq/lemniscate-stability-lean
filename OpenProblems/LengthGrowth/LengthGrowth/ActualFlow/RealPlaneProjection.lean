import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complementary real invariant planes for the circular linearization. -/

noncomputable section
namespace LengthGrowth.RotatingFront.RealPlanes
set_option maxHeartbeats 1200000

def w (h : ℝ) := 5/4+2*h^2
def u (o h : ℝ) := o/(4*h)
def v (o h : ℝ) := w h + u o h
def planeF (o h k p : ℝ) := (3/2-v o h)*k+2*h*p
def planeG (o h k p : ℝ) := (o-2*h*v o h)*k+(3/2-v o h+4*h^2)*p

structure Root (o a : ℝ) : Prop where
  omega : 0.11503 < o ∧ o < 0.11504
  range : 0.2895 < a ∧ a < 0.2896
  eq : 16*a^2*(w a^2-2) = o^2

variable {o a h : ℝ}

theorem exists_root (ho : 0.11503 < o ∧ o < 0.11504) : ∃ a, Root o a := by
  let f := fun x : ℝ => 16*x^2*(w x^2-2)
  have c : Continuous f := by unfold f w; fun_prop
  have s : o^2 ∈ Set.Ioo (f 0.2895) (f 0.2896) := by
    have d := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.11503) ho.1.le 2
    have e := pow_le_pow_left₀ (by linarith only [ho.1] : 0≤o) ho.2.le 2
    constructor <;> unfold f w <;> norm_num at * <;> linarith
  obtain ⟨a,ha,hf⟩ := intermediate_value_Ioo (by norm_num : (0.2895:ℝ)≤0.2896) c.continuousOn s
  exact ⟨a,ho,ha,hf⟩

theorem Root.abs_h (H : Root o a) (hh : h = a ∨ h = -a) :
    0.2895 ≤ |h| ∧ |h| ≤ 0.2896 := by
  have e : |h| = a := by
    have p : 0 ≤ a := by linarith only [H.range.1]
    rcases hh with rfl|rfl <;> simp [abs_of_nonneg p]
  rw [e]
  exact ⟨H.range.1.le,H.range.2.le⟩

theorem Root.h_square (H : Root o a) (hh : h = a ∨ h = -a) :
    0.08381 ≤ h^2 ∧ h^2 ≤ 0.08387 := by
  obtain ⟨l,b⟩ := H.abs_h hh
  have s := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.2895) l 2
  have t := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at s t
  constructor <;> linarith only [s,t]

theorem Root.w_bounds (H : Root o a) (hh : h = a ∨ h = -a) :
    1.41762 ≤ w h ∧ w h ≤ 1.41774 := by
  obtain ⟨l,b⟩ := H.h_square hh
  unfold w
  constructor <;> linarith only [l,b]

theorem Root.abs_u (H : Root o a) (hh : h = a ∨ h = -a) :
    |u o h| ≤ 0.1 := by
  have b := (H.abs_h hh).1
  rw [u,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by linarith only [H.omega.1] : 0<o)]
  apply (div_le_iff₀ (by linarith only [b] : 0<4*|h|)).mpr
  linarith only [b,H.omega.2]

theorem Root.frequency (H : Root o a) (hh : h = a ∨ h = -a) :
    4*h*u o h = o := by
  have n : h ≠ 0 := abs_pos.mp (by linarith only [(H.abs_h hh).1])
  exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) n)

theorem Root.product (H : Root o a) (hh : h = a ∨ h = -a) :
    v o h * (w h-u o h) = 2 := by
  have r : 16*h^2*(w h^2-2) = o^2 := by
    rcases hh with rfl|rfl
    · exact H.eq
    · simpa [w] using H.eq
  rw [←H.frequency hh] at r
  have n : h ≠ 0 := abs_pos.mp (by linarith only [(H.abs_h hh).1])
  apply mul_left_cancel₀ (show 16*h^2 ≠ 0 by positivity)
  unfold v
  linarith only [r]

theorem Root.parameters (H : Root o a) (hh : h = a ∨ h = -a) :
    |h| ≤ 3/10 ∧ 13/10 ≤ v o h ∧ v o h ≤ 8/5 ∧ |o-2*h*v o h| ≤ 9/10 ∧
    0 ≤ 3/2-v o h+4*h^2 ∧ 3/2-v o h+4*h^2 ≤ 11/20 ∧ h*(o-2*h*v o h) ≤ 0 := by
  obtain ⟨wl,wu⟩ := H.w_bounds hh
  obtain ⟨ul,uu⟩ := abs_le.mp (H.abs_u hh)
  obtain ⟨sl,su⟩ := H.h_square hh
  have hi := (H.abs_h hh).2
  have e : o-2*h*v o h = -2*h*(w h-u o h) := by
    unfold v
    linarith only [H.frequency hh]
  have low : 0 ≤ w h-u o h := by linarith only [wl,uu]
  have up : w h-u o h ≤ 1.52 := by linarith only [wu,ul]
  rw [e]
  unfold v
  refine ⟨by linarith only [hi],by linarith only [wl,ul],by linarith only [wu,uu],
    ?_,by linarith only [wu,uu,sl],by linarith only [wl,ul,su],?_⟩
  · rw [abs_mul,abs_mul,abs_of_nonneg low,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul hi up low (by norm_num : (0:ℝ)≤0.2896)]
  · linarith only [mul_nonneg (sq_nonneg h) low]

/-- The four-coordinate generator acts on either plane through the indicated
two-coordinate generator. -/
theorem Root.invariant (H : Root o a) (hh : h = a ∨ h = -a) (k p : ℝ) :
    planeF o h k p - 3/2*k = -v o h*k+2*h*p ∧
    planeF o h p (-v o h*k+2*h*p) = planeG o h k p-o*k ∧
    planeG o h p (-v o h*k+2*h*p) = -k/2-planeF o h k p := by
  unfold planeF planeG
  refine ⟨by ring,by ring,?_⟩
  have r := congrArg (fun x : ℝ => k*x) (H.product hh)
  have f := congrArg (fun x : ℝ => p*x) (H.frequency hh)
  unfold v w at *
  linarith only [r,f]

def det (o h : ℝ) := 4*u o h^2+16*h^2*w h
def off (o h : ℝ) := u o h^2 - w h*(3/2-w h)

def projK (o h k p F G : ℝ) :=
  k/2+(2*u o h*(w h-1)*k+4*h*(w h-1)*p-2*u o h*F-4*h*G)/det o h

def projP (o h k p F G : ℝ) :=
  p/2+(4*h*off o h*k+2*u o h*(w h-1)*p+4*h*w h*F-2*u o h*G)/det o h

theorem Root.det_bound (H : Root o a) (hh : h = a ∨ h = -a) : 1.9 ≤ det o h := by
  have r := mul_le_mul (H.h_square hh).1 (H.w_bounds hh).1
    (by norm_num : (0:ℝ)≤1.41762) (sq_nonneg _)
  unfold det
  linarith only [r,sq_nonneg (u o h)]

theorem Root.off_bound (H : Root o a) (hh : h = a ∨ h = -a) : |off o h| ≤ 0.12 := by
  obtain ⟨wl,wu⟩ := H.w_bounds hh
  have pos : 0 ≤ 3/2-w h := by linarith only [wu]
  have size : 3/2-w h ≤ 0.083 := by linarith only [wl]
  have small := pow_le_pow_left₀ (abs_nonneg _) (H.abs_u hh) 2
  rw [sq_abs] at small
  have low := mul_nonneg (by linarith only [wl] : 0 ≤ w h) pos
  have hi := mul_le_mul wu size pos (by norm_num : (0:ℝ) ≤ 1.41774)
  unfold off
  exact abs_le.mpr ⟨by linarith only [hi,sq_nonneg (u o h)],by linarith only [small,low]⟩

private theorem w_neg (h : ℝ) : w (-h) = w h := by simp [w]
private theorem u_neg (o h : ℝ) : u o (-h) = -u o h := by simp [u,div_neg]
private theorem det_neg (o h : ℝ) : det o (-h) = det o h := by simp [det,w_neg,u_neg]
private theorem off_neg (o h : ℝ) : off o (-h) = off o h := by simp [off,w_neg,u_neg]

private theorem planeG_alt (o h k p : ℝ) (e : 4*h*u o h = o) :
    planeG o h k p = -2*h*(w h-u o h)*k+(w h-1-u o h)*p := by
  unfold planeG v w
  linarith only [congrArg (fun r : ℝ => k*r) e]

theorem Root.decompose (H : Root o a) (k p F G : ℝ) :
    let ks := projK o (-a) k p F G
    let ps := projP o (-a) k p F G
    let ku := projK o a k p F G
    let pu := projP o a k p F G
    ks + ku = k ∧ ps + pu = p ∧
    planeF o (-a) ks ps + planeF o a ku pu = F ∧
    planeG o (-a) ks ps + planeG o a ku pu = G := by
  have n : det o a ≠ 0 := ne_of_gt (by linarith only [H.det_bound (Or.inl rfl)])
  dsimp only
  rw [planeG_alt o (-a) _ _ (H.frequency (Or.inr rfl)),
    planeG_alt o a _ _ (H.frequency (Or.inl rfl))]
  simp only [planeF,v,projK,projP,det_neg,off_neg,w_neg,u_neg]
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · ring
  · field_simp [n]
    unfold det off w
    ring
  · field_simp [n]
    unfold det off w
    ring

/-- Row sums of the two correction numerators, before division by the determinant. -/
theorem Root.row_bounds (H : Root o a) (hh : h = a ∨ h = -a) :
    |2*u o h*(w h-1)| + |4*h*(w h-1)| + |-2*u o h| + |-4*h| ≤ 1.1*det o h ∧
    |4*h*off o h| + |2*u o h*(w h-1)| + |4*h*w h| + |-2*u o h| ≤ 1.1*det o h := by
  obtain ⟨wl,wu⟩ := H.w_bounds hh
  have hi : |h| ≤ 0.29 := by linarith only [(H.abs_h hh).2]
  have wi : |w h| ≤ 1.42 := abs_le.mpr ⟨by linarith only [wl],by linarith only [wu]⟩
  have ji : |w h-1| ≤ 0.42 := abs_le.mpr ⟨by linarith only [wl],by linarith only [wu]⟩
  have ui := H.abs_u hh
  have q₁ := mul_le_mul ui ji (abs_nonneg _) (by norm_num)
  have q₂ := mul_le_mul hi ji (abs_nonneg _) (by norm_num)
  have q₃ := mul_le_mul hi (H.off_bound hh) (abs_nonneg _) (by norm_num)
  have q₄ := mul_le_mul hi wi (abs_nonneg _) (by norm_num)
  have d := H.det_bound hh
  simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  constructor
  · linarith only [ui,hi,q₁,q₂,d]
  · linarith only [ui,q₁,q₃,q₄,d]

private theorem eval_row {k p F G R A B C D t r x : ℝ} (hk : |k| ≤ R) (hp : |p| ≤ R)
    (hF : |F| ≤ R) (hG : |G| ≤ R) (ht : |t| ≤ R) (hr : 0 < r)
    (hx : x=A*k+B*p+C*F+D*G)
    (hw : |A|+|B|+|C|+|D| ≤ 1.1*r) :
    |t/2+x/r| ≤ 1.6*R := by
  have s : |x| ≤ (1.1*r)*R := by
    rw [hx]
    calc
      _ ≤ |A*k+B*p+C*F|+|D*G| := abs_add_le _ _
      _ ≤ |A*k+B*p|+|C*F|+|D*G| := add_le_add_left (abs_add_le _ _) _
      _ ≤ |A*k|+|B*p|+|C*F|+|D*G| := by gcongr; exact abs_add_le _ _
      _ ≤ |A| * R+|B| * R+|C| * R+|D| * R := by simp only [abs_mul]; gcongr
      _ = (|A|+|B|+|C|+|D|)*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw ((abs_nonneg k).trans hk)
  have d : |x/r| ≤ 1.1*R := by
    rw [abs_div,abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    linarith only [s]
  have z := abs_add_le (t/2) (x/r)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at z
  linarith only [z,ht,d]

theorem Root.project_bound (H : Root o a) (hh : h = a ∨ h = -a) {k p F G R : ℝ}
    (hk : |k| ≤ R) (hp : |p| ≤ R) (hF : |F| ≤ R) (hG : |G| ≤ R) :
    |projK o h k p F G| ≤ 1.6*R ∧ |projP o h k p F G| ≤ 1.6*R := by
  obtain ⟨r,s⟩ := H.row_bounds hh
  have d : 0 < det o h := by linarith only [H.det_bound hh]
  unfold projK projP
  exact ⟨eval_row hk hp hF hG hk d (by ring) r,eval_row hk hp hF hG hp d (by ring) s⟩

/-- Projection is the identity on its own plane, and zero on the other one. -/
theorem Root.graph_projections (H : Root o a) (hh : h = a ∨ h = -a) (k p : ℝ) :
    let F := planeF o h k p
    let G := planeG o h k p
    projK o h k p F G = k ∧ projP o h k p F G = p ∧
    projK o (-h) k p F G = 0 ∧ projP o (-h) k p F G = 0 := by
  have n : det o h ≠ 0 := ne_of_gt (by linarith only [H.det_bound hh])
  dsimp only
  rw [planeG_alt o h _ _ (H.frequency hh)]
  simp only [planeF,v,projK,projP,det_neg,off_neg,w_neg,u_neg]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [n] <;> unfold det <;> (try unfold off) <;> unfold w <;> ring

def boundaryF (o a k p F : ℝ) := (v o (-a)-3/2)*k + 2*a*p + F
def boundaryG (o a k p G : ℝ) := (-o-2*a*v o (-a))*k + (v o (-a)-3/2-4*a^2)*p + G
def testF (k p F : ℝ) := -0.18162*k + 0.57913*p + F
def testG (k p G : ℝ) := -0.87855*k - 0.51701*p + G

theorem boundary_kernel (o a k p F G : ℝ) :
    boundaryF o a k p F = 0 ∧ boundaryG o a k p G = 0 ↔
      F = planeF o (-a) k p ∧ G = planeG o (-a) k p := by
  unfold boundaryF boundaryG planeF planeG
  constructor <;> rintro ⟨s,t⟩ <;> constructor <;> linarith only [s,t]

theorem Root.stable_v (H : Root o a) : 1.3182 ≤ v o (-a) ∧ v o (-a) ≤ 1.3185 := by
  have ap : 0 < 4*a := by linarith only [H.range.1]
  have lo : 0.0993 ≤ u o a := (le_div_iff₀ ap).mpr (by linarith only [H.range.2,H.omega.1])
  have hi : u o a ≤ 0.0994 := (div_le_iff₀ ap).mpr (by linarith only [H.range.1,H.omega.2])
  obtain ⟨wl,wu⟩ := H.w_bounds (Or.inl rfl)
  rw [v,w_neg,u_neg]
  constructor <;> linarith only [lo,hi,wl,wu]

theorem Root.boundary_rows (H : Root o a) :
    |(v o (-a)-3/2)-(-0.18162)| + |2*a-0.57913| ≤ 0.001 ∧
    |(-o-2*a*v o (-a))-(-0.87855)| + |(v o (-a)-3/2-4*a^2)-(-0.51701)| ≤ 0.001 := by
  obtain ⟨sl,su⟩ := H.h_square (Or.inl rfl)
  obtain ⟨vl,vu⟩ := H.stable_v
  obtain ⟨ol,ou⟩ := H.omega
  obtain ⟨al,au⟩ := H.range
  have ml := mul_le_mul al.le vl (by norm_num) (by linarith only [al])
  have mu := mul_le_mul au.le vu (by linarith only [vl]) (by norm_num)
  have e₁ : |(v o (-a)-3/2)-(-0.18162)| ≤ 0.0002 := by
    rw [abs_le]; constructor <;> linarith only [vl,vu]
  have e₂ : |2*a-0.57913| ≤ 0.0002 := by
    rw [abs_le]; constructor <;> linarith only [al,au]
  have e₃ : |(-o-2*a*v o (-a))-(-0.87855)| ≤ 0.0003 := by
    rw [abs_le]; constructor <;> linarith only [ol,ou,ml,mu]
  have e₄ : |(v o (-a)-3/2-4*a^2)-(-0.51701)| ≤ 0.0003 := by
    rw [abs_le]; constructor <;> linarith only [vl,vu,sl,su]
  exact ⟨by linarith only [e₁,e₂],by linarith only [e₃,e₄]⟩

private theorem bound_two {k p R A B r : ℝ} (hk : |k| ≤ R) (hp : |p| ≤ R)
    (row : |A| + |B| ≤ r) : |A*k+B*p| ≤ r*R := by
  calc
    _ ≤ |A*k|+|B*p| := abs_add_le _ _
    _ ≤ |A| * R + |B| * R := by simp only [abs_mul]; gcongr
    _ = (|A|+|B|)*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right row ((abs_nonneg k).trans hk)

theorem Root.boundary_error (H : Root o a) {k p R : ℝ} (hk : |k| ≤ R) (hp : |p| ≤ R)
    (F G : ℝ) :
    |boundaryF o a k p F - testF k p F| ≤ 0.001*R ∧
    |boundaryG o a k p G - testG k p G| ≤ 0.001*R := by
  unfold boundaryF testF boundaryG testG
  constructor
  · convert bound_two hk hp H.boundary_rows.1 using 2
    ring
  · convert bound_two hk hp H.boundary_rows.2 using 2
    ring

theorem test_bound {k p F G R : ℝ} (hk : |k| ≤ R) (hp : |p| ≤ R)
    (hF : |F| ≤ R) (hG : |G| ≤ R) :
    |testF k p F| ≤ 3*R ∧ |testG k p G| ≤ 3*R := by
  have a := bound_two hk hp (by norm_num : |(-0.18162:ℝ)| + |(0.57913:ℝ)| ≤ 2)
  have b := bound_two hk hp (by norm_num : |(-0.87855:ℝ)| + |(-0.51701:ℝ)| ≤ 2)
  unfold testF testG
  constructor
  · exact (abs_add_le _ _).trans (by linarith only [a,hF])
  · rw [sub_eq_add_neg,←neg_mul]
    exact (abs_add_le _ _).trans (by linarith only [b,hG])

theorem Root.boundary_bound (H : Root o a) {k p F G R : ℝ} (hk : |k| ≤ R) (hp : |p| ≤ R)
    (hF : |F| ≤ R) (hG : |G| ≤ R) :
    |boundaryF o a k p F| ≤ 4*R ∧ |boundaryG o a k p G| ≤ 4*R := by
  obtain ⟨a₁,b₁⟩ := test_bound hk hp hF hG
  obtain ⟨a₂,b₂⟩ := H.boundary_error hk hp F G
  have r := (abs_nonneg _).trans hk
  exact ⟨by linarith only [a₁,a₂,r,abs_sub_abs_le_abs_sub (boundaryF o a k p F) (testF k p F)],
    by linarith only [b₁,b₂,r,abs_sub_abs_le_abs_sub (boundaryG o a k p G) (testG k p G)]⟩

#print axioms exists_root
#print axioms Root.invariant
#print axioms Root.parameters
#print axioms Root.decompose
#print axioms Root.graph_projections
#print axioms Root.project_bound
#print axioms boundary_kernel
#print axioms Root.boundary_error
#print axioms Root.boundary_bound

end LengthGrowth.RotatingFront.RealPlanes
