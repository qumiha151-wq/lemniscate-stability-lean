import SolitonClassification.Contact.Charts
import SolitonClassification.Contact.Observation

/-! Rescaling to a fixed box and synchronizing the two arcs by their projection. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

/-- Horizontal and vertical tangent components, two curvature variables,
two components of the similarity field and three constants. -/
inductive Index where
  | h | v | k | j | u | w | a | b | flip
  deriving DecidableEq, Fintype

def flow {R : Type} [CommRing R] (half : R) (z : Index → R) : Index → R
  | .h => -(z .flip * z .k)*z .v
  | .v => z .flip*z .k*z .h
  | .k => z .j
  | .j => -z .w-half*z .k^3
  | .u => z .a + z .k * z .w
  | .w => z .b - z .k * z .u
  | .a | .b | .flip => 0

namespace Patch
variable {e : ℂ} (A : Patch e) (D : ℝ)

def data (x : ℝ) : Index → ℝ
  | .h => A.H x
  | .v => A.V x
  | .k => A.Z.m.curve.k (A.back x)/D
  | .j => A.Z.m.curve.v (A.back x)/D^2
  | .u => A.Z.m.along (A.back x)/D^3
  | .w => A.Z.m.across (A.back x)/D^3
  | .a => 1/D^4
  | .b => A.Z.m.rot/D^4
  | .flip => A.Z.hand

theorem within (d : A.Z.L≤D) (x : ℝ) (i : Index) : |A.data D x i|≤2 := by
  have b := A.Z.cuboid
  have p := A.Z.length_pos
  have k := p.trans_le d
  have j : 1≤D^4 := one_le_pow₀ (b.one.trans d)
  cases i
  · exact (A.Z.h_cap e _).trans A.axis
  · exact (A.Z.v_cap e _).trans A.axis
  · rw [data,abs_div,abs_of_pos k,div_le_iff₀ k]
    linarith only [b.k (A.back x),d,k]
  · rw [data,abs_div,abs_of_pos (pow_pos k 2),div_le_iff₀ (pow_pos k 2)]
    linarith only [b.v (A.back x),pow_le_pow_left₀ p.le d 2,pow_pos k 2]
  · rw [data,abs_div,abs_of_pos (pow_pos k 3),div_le_iff₀ (pow_pos k 3)]
    linarith only [b.u (A.back x),pow_le_pow_left₀ p.le d 3,pow_pos k 3]
  · rw [data,abs_div,abs_of_pos (pow_pos k 3),div_le_iff₀ (pow_pos k 3)]
    linarith only [b.w (A.back x),pow_le_pow_left₀ p.le d 3,pow_pos k 3]
  · rw [data,abs_div,abs_of_pos (pow_pos k 4),div_le_iff₀ (pow_pos k 4),abs_one]
    linarith only [j]
  · rw [data,abs_div,abs_of_pos (pow_pos k 4),div_le_iff₀ (pow_pos k 4)]
    linarith only [b.rot,pow_le_pow_left₀ p.le d 4,j]
  · rw [data,A.Z.flip];norm_num

theorem data_rate (d : 0<D) {x : ℝ} (p : x∈A.domain) (i : Index) :
    HasDerivAt (fun y => A.data D y i)
      (D*(A.Z.speed*A.H x)⁻¹*flow (1/2) (A.data D x) i) x := by
  have n := A.nonzero p
  have u := A.Z.positive.ne'
  have j := A.inv p
  cases i
  · apply ((A.Z.dh e (A.back x)).comp x j).congr_deriv
    simp only [flow,data,V,Function.comp_apply]
    field_simp
  · apply ((A.Z.dv e (A.back x)).comp x j).congr_deriv
    simp only [flow,data]
    change _ * (A.Z.speed*A.H x)⁻¹ = _
    rw [show A.Z.h e (A.back x)=A.H x by rfl]
    field_simp
  · apply (((A.Z.m.curve.dk (A.back x)).comp x j).div_const D).congr_deriv
    simp only [flow,data]
    field_simp
  · apply (((A.Z.m.v_rate (A.back x)).comp x j).div_const (D^2)).congr_deriv
    simp only [flow,data]
    field_simp
  · apply (((A.Z.m.along_rate (A.back x)).comp x j).div_const (D^3)).congr_deriv
    simp only [flow,data,A.Z.cuboid.anchor.scale]
    field_simp
  · apply (((A.Z.m.across_rate (A.back x)).comp x j).div_const (D^3)).congr_deriv
    simp only [flow,data]
    field_simp
  all_goals simp only [data,flow,mul_zero];exact hasDerivAt_const x _

end Patch

end

section

open Observation MvPolynomial
abbrev Both := Bool × Index

def bundle (x y : Index → ℝ) : Both → ℝ
  | (false,i) => x i
  | (true,i) => y i

def system (i : Both) : Pol Both :=
  X (!i.1,.h)*flow (C (1/2:ℝ)) (fun idx => X (i.1,idx)) i.2

def det : Pol Both := X (false,.v)*X (true,.h) - X (true,.v)*X (false,.h)

theorem sys_left (x y : Index → ℝ) (i : Index) :
    eval (bundle x y) (system (false,i))=y .h*flow (1/2) x i := by
  cases i <;> simp [system,bundle,flow]

theorem sys_right (x y : Index → ℝ) (i : Index) :
    eval (bundle x y) (system (true,i))=x .h*flow (1/2) y i := by
  cases i <;> simp [system,bundle,flow]

namespace Patch
variable {e : ℂ} (A B : Patch e)

def common := max (A.Z.L/A.Z.speed) (B.Z.L/B.Z.speed)
def state (x : ℝ) := bundle (A.data (A.common B * A.Z.speed) x)
  (B.data (A.common B * B.Z.speed) x)
def pace (x : ℝ) := A.common B/(A.H x*B.H x)
def gap := A.graph-B.graph

theorem left : A.Z.L≤A.common B*A.Z.speed :=
  (div_le_iff₀ A.Z.positive).mp (le_max_left _ _)

theorem right : B.Z.L≤A.common B*B.Z.speed :=
  (div_le_iff₀ B.Z.positive).mp (le_max_right _ _)

theorem large : 0<A.common B :=
  (div_pos A.Z.length_pos A.Z.positive).trans_le (le_max_left _ _)

theorem compact (x : ℝ) (i : Both) : |A.state B x i|≤2 := by
  rcases i with ⟨_|_,i⟩
  · exact A.within _ (A.left B) x i
  · exact B.within _ (A.right B) x i

variable {A B} {x : ℝ}

theorem progresses (a : x∈A.domain) (b : x∈B.domain) : A.pace B x≠0 :=
  div_ne_zero (A.large B).ne' (mul_ne_zero (A.nonzero a) (B.nonzero b))

theorem pace_cap (a : x∈A.domain) (b : x∈B.domain) : |A.pace B x|≤4*A.common B := by
  have h := mul_ne_zero (A.nonzero a) (B.nonzero b)
  rw [pace,abs_div,abs_of_pos (A.large B),div_le_iff₀ (abs_pos.mpr h),abs_mul]
  have q := mul_le_mul (A.dh_bound a) (B.dh_bound b) (by norm_num) (abs_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left q (A.large B).le]

theorem moving (a : x∈A.domain) (b : x∈B.domain) :
    Moving system (A.state B) x (A.pace B x) := by
  have s := A.Z.positive.ne'
  have t := B.Z.positive.ne'
  have g := A.nonzero a
  have j := B.nonzero b
  rintro ⟨_|_,i⟩
  · apply (A.data_rate _ (mul_pos (A.large B) A.Z.positive) a i).congr_deriv
    rw [state,sys_left,pace,show B.data (A.common B*B.Z.speed) x .h=B.H x from rfl]
    field_simp
  · apply (B.data_rate _ (mul_pos (A.large B) B.Z.positive) b i).congr_deriv
    rw [state,sys_right,pace,show A.data (A.common B*A.Z.speed) x .h=A.H x from rfl]
    field_simp

theorem gap_rate (a : x∈A.domain) (b : x∈B.domain) :
    HasDerivAt (A.gap B) ((A.H x * B.H x)⁻¹ * eval (A.state B x) det) x := by
  have g := A.nonzero a
  have j := B.nonzero b
  apply ((A.dy a).sub (B.dy b)).congr_deriv
  simp only [det,state,map_sub,map_mul,eval_X,bundle,data]
  field_simp

end Patch

end

end ClosedSimilarity.ShapeMoments.Contact
