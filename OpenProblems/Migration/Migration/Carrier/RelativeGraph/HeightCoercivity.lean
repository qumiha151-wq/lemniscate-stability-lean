import Migration.Carrier.RelativeGraph.DefectScale

/-! # A localized coercive estimate for relative height and tilt -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
variable {a b e f g h r m i j A B L x y z : ℝ}

/-- The first and second arclength derivatives of the weight are i and j.
The weight itself is a². Near the support boundary e allows a small error. -/
structure Local (a e i j m f g A B : ℝ) : Prop where
  root : 0≤a
  margin : 0≤e
  pos : 0≤m
  first : |i| ≤ m*a*(a+e)
  unit : |i| ≤ a*(a+e)
  second : |j| ≤ m*a*(a+e)
  error : |A|+|B| ≤ m^2*|f| + m*|g|

/-- Bulk term after one integration by parts in the relative height equation. -/
def bulk (a i j r f g h A B : ℝ) :=
  -(a^2*(g^2+h^2)) - i*f*g + (i*(r-2*g)-j*f)*h +
    (a^2*(h-f)-i*(r-2*g)+j*f)*A + (a^2*(r-g)-i*f)*B

def transfer (a i f g h : ℝ) := i*f*g+a^2*(g^2+f*h)
def density (a r f : ℝ) := a^2*(r^2+f^2)
def slopeDensity (a i r f g : ℝ) := i*(r^2+f^2)+2*a^2*f*(r+g)

theorem squares (m x y z : ℝ) :
    m*x*y + m*(x+2*y)*z + (z+(2+m)*x+3*y)*(m^2*x+m*y) ≤
      (z^2+y^2)/4 + 64*(m^2+m^4)*x^2 + 40*m^2*y^2 := by
  linear_combination (sq_nonneg (z-8*m*x))/16 + (sq_nonneg (z-8*m^2*x))/16 +
    (sq_nonneg (z-12*m*y))/8 + (sq_nonneg (y-12*m*y))/8 + (sq_nonneg (y-24*m*x))/16 +
    2*(sq_nonneg (m*x-m*y)) + (sq_nonneg (m*x-m^2*x))/2 + (39/2)*(sq_nonneg (m*x)) +
    (119/2)*(sq_nonneg (m^2*x)) + 2*(sq_nonneg (m*y)) + (sq_nonneg y)/16

end

/-! ## Bounding the weight derivatives in the divergence identity -/

section
variable {a b e f g h r m i j A B L x y z : ℝ}
namespace Local
variable (s : Local a e i j m f g A B)
include s

theorem derivative_terms :
    |i*(r-2*g)-j*f| ≤ m*a*((a+e)*(|r| + |f|)+2*((a+e)*|g|)) := by
  have u := s.root
  have v := s.margin
  have w := s.pos
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have h : |r-2*g| ≤ |r| + 2*|g| := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ m*a*(a+e)*(|r| + 2*|g|)+m*a*(a+e)*|f| := by
      gcongr <;> first | exact s.first | exact s.second
    _ = _ := by ring

theorem coefficient_A :
    |a^2*(h-f)-i*(r-2*g)+j*f| ≤
      (a+e)*(a*|h| + (2+m)*((a+e)*(|r| + |f|))+3*((a+e)*|g|)) := by
  have u := s.root
  have v := s.margin
  have w := s.pos
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add_left (abs_sub _ _) _)
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg u]
  have k : |r-2*g| ≤ |r| + 2*|g| := by simpa using abs_sub r (2*g)
  calc
    _ ≤ a^2*(|h| + |f|)+a*(a+e)*(|r| + 2*|g|)+m*a*(a+e)*|f| := by
      gcongr <;> first | exact s.unit | exact s.second | exact abs_sub _ _
    _ ≤ _ := by apply sub_nonneg.mp; ring_nf; positivity

end Local

end

/-! ## The error contribution to the localized first-derivative energy -/

section
variable {a b e f g h r m i j A B L x y z : ℝ}
namespace Local
variable (s : Local a e i j m f g A B)
include s

theorem coefficient_B :
    |a^2*(r-g)-i*f| ≤
      (a+e)*(a*|h| + (2+m)*((a+e)*(|r| + |f|))+3*((a+e)*|g|)) := by
  have u := s.root
  have v := s.margin
  have w := s.pos
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg u]
  calc
    _ ≤ a^2*(|r| + |g|)+a*(a+e)*|f| := by gcongr <;> first | exact s.unit | exact abs_sub _ _
    _ ≤ _ := by apply sub_nonneg.mp; ring_nf; positivity

theorem interaction :
    (a^2*(h-f)-i*(r-2*g)+j*f)*A + (a^2*(r-g)-i*f)*B ≤
      (a*|h| + (2+m)*((a+e)*(|r| + |f|))+3*((a+e)*|g|)) *
      (m^2*((a+e)*(|r| + |f|))+m*((a+e)*|g|)) := by
  have u := s.root
  have v := s.margin
  have w := s.pos
  let U := a*|h| + (2+m)*((a+e)*(|r| + |f|))+3*((a+e)*|g|)
  apply le_trans (add_le_add (le_abs_self _) (le_abs_self _))
  rw [abs_mul,abs_mul (_-i*f)]
  calc
    _ ≤ (a+e)*U*|A| + (a+e)*U*|B| := by
      exact add_le_add (mul_le_mul_of_nonneg_right s.coefficient_A (abs_nonneg _))
        (mul_le_mul_of_nonneg_right s.coefficient_B (abs_nonneg _))
    _ = (a+e)*U*(|A| + |B|) := by ring
    _ ≤ (a+e)*U*(m^2*|f| + m*|g|) :=
      mul_le_mul_of_nonneg_left s.error (by unfold U; positivity)
    _ ≤ _ := by unfold U; apply sub_nonneg.mp; ring_nf; positivity

theorem bulk_estimate :
    bulk a i j r f g h A B ≤
      -(a^2*(g^2+h^2)) + ((a*|h|)^2+((a+e)*|g|)^2)/4 +
        64*(m^2+m^4)*((a+e)*(|r| + |f|))^2 + 40*m^2*((a+e)*|g|)^2 := by
  have u := s.root
  have v := s.margin
  have w := s.pos
  have k : -(i*f*g) ≤ m*((a+e)*(|r| + |f|))*((a+e)*|g|) := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul]
    calc
      _ ≤ m*a*(a+e)*|f| * |g| := by gcongr; exact s.first
      _ ≤ _ := by apply sub_nonneg.mp; ring_nf; positivity
  have l : (i*(r-2*g)-j*f)*h ≤
      m*((a+e)*(|r| + |f|)+2*((a+e)*|g|))*(a*|h|) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right s.derivative_terms (abs_nonneg _)).trans
      (by apply le_of_eq; ring)
  have n := s.interaction (r:=r) (h:=h)
  have y := squares m ((a+e)*(|r| + |f|)) ((a+e)*|g|) (a*|h|)
  unfold bulk
  linear_combination k+l+n+y

end Local

end

/-! ## Separating the cutoff margin from the energy at the current time -/

section
variable {a b e f g h r m i j A B L x y z : ℝ}

theorem enclose (a e r f : ℝ) :
    ((a+e)*(|r| + |f|))^2 ≤ 4*(a^2+e^2)*(r^2+f^2) := by
  have k : (a+e)^2 ≤ 2*(a^2+e^2) := by nlinarith [sq_nonneg (a-e)]
  have p : (|r| + |f|)^2 ≤ 2*(r^2+f^2) := by nlinarith [sq_nonneg (|r| - |f|),sq_abs r,sq_abs f]
  rw [mul_pow]
  exact (mul_le_mul k p (sq_nonneg _) (by positivity)).trans (by apply le_of_eq; ring)

namespace Local
variable (s : Local a e i j m f g A B)
include s

theorem rough :
    bulk a i j r f g h A B ≤
      -a^2*(g^2+h^2)/2 + 256*(m^2+m^4)*(a^2+e^2)*(r^2+f^2) +
        80*m^2*a^2*g^2 + (1/2+80*m^2)*e^2*g^2 := by
  apply s.bulk_estimate.trans
  have d : ((a+e)*|g|)^2 ≤ 2*(a^2+e^2)*g^2 := by
    rw [mul_pow,sq_abs]
    gcongr
    nlinarith [sq_nonneg (a-e)]
  rw [show (a*|h|)^2 = a^2*h^2 by rw [mul_pow,sq_abs]]
  linear_combination (1/4+40*m^2)*d + (64*(m^2+m^4))*(enclose a e r f) +
    (sq_nonneg (a*h))/4

theorem eliminate :
    80*m^2*(a^2*g^2-transfer a i f g h) ≤
      a^2*(g^2+h^2)/8 + 38400*m^4*(a^2+e^2)*f^2 := by
  have u := s.root
  have v := s.margin
  have b : -(i*f*g) ≤ a*(a+e)*|f| * |g| := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul]
    gcongr
    exact s.unit
  have j₁ : 80*m^2*(-(i*f*g)) ≤ a^2*g^2/8 + 25600*m^4*(a^2+e^2)*f^2 := by
    apply (mul_le_mul_of_nonneg_left b (by positivity : 0≤80*m^2)).trans
    conv_rhs => rw [←sq_abs g,←sq_abs f]
    linear_combination (sq_nonneg (a*|g| - 320*m^2*(a+e)*|f|))/8 +
      12800*(sq_nonneg (m^2*(a-e)*|f|))
  unfold transfer
  linear_combination j₁ + (sq_nonneg (a*h+320*m^2*a*f))/8 +
    12800*(sq_nonneg (m^2*e*f))

end Local

end

/-! ## Absorb the square of the curvature discrepancy by an exact derivative -/

section
variable {a b e f g h r m i j A B L x y z : ℝ}
namespace Local
variable (s : Local a e i j m f g A B)
include s

theorem density_loss (l : 0≤L) :
    L*(density a r f + |slopeDensity a i r f g|) ≤
      a^2*g^2/8 + (4*L+8*L^2)*(a^2+e^2)*(r^2+f^2) := by
  have b : |i| ≤ 2*(a^2+e^2) := s.unit.trans (by nlinarith [sq_nonneg a,sq_nonneg (a-e)])
  have y : |slopeDensity a i r f g| ≤
      2*(a^2+e^2)*(r^2+f^2)+a^2*(f^2+r^2)+2*a^2*|f| * |g| := by
    unfold slopeDensity
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤r^2+f^2),
      abs_of_nonneg (by positivity : 0≤2*a^2)]
    calc
      _ ≤ 2*(a^2+e^2)*(r^2+f^2) + 2*a^2*|f| * (|r| + |g|) := by
        gcongr; exact abs_add_le _ _
      _ ≤ _ := by
        have v : 2*|f| * |r| ≤ f^2+r^2 := by
          nlinarith [sq_abs f,sq_abs r,sq_nonneg (|f| - |r|)]
        linear_combination a^2*v
  have e₁ : 2*L*a^2*|f| * |g| ≤ a^2*g^2/8+8*L^2*a^2*f^2 := by
    conv_rhs => rw [←sq_abs g,←sq_abs f]
    linear_combination (sq_nonneg (a*|g| - 8*L*a*|f|))/8
  unfold density
  linear_combination L*y+e₁+2*L*(sq_nonneg (e*r))+2*L*(sq_nonneg (e*f))+
    8*(sq_nonneg (L*a*r))+8*(sq_nonneg (L*e*f))+8*(sq_nonneg (L*e*r))

theorem balance (l : 0≤L) :
    bulk a i j r f g h A B + L*(density a r f + |slopeDensity a i r f g|) -
        80*m^2*transfer a i f g h + a^2*(g^2+h^2)/4 ≤
      (256*m^2+38656*m^4+4*L+8*L^2)*(a^2+e^2)*(r^2+f^2) +
        (1/2+80*m^2)*e^2*g^2 := by
  linear_combination (s.rough (r:=r) (h:=h)) + (s.eliminate (h:=h)) +
    (s.density_loss (r:=r) l) + (sq_nonneg (a*h))/8 +
    38400*(sq_nonneg (m^2*a*r)) + 38400*(sq_nonneg (m^2*e*r))

end Local

end

/-! ## Substitute the geometric estimates and isolate exact derivatives -/

section
variable {a b e f g h r m i j A B L x y z : ℝ}

variable {c d k p q u v : ℝ}

theorem from_arc (s : Scale c d k p q r z m) (ha : 0≤a) (he : 0≤e)
    (b : |i| ≤ 128*m*a*(a+e)) (w : |i| ≤ a*(a+e)) (l : |j| ≤ 128*m*a*(a+e)) :
    Local a e i j (128*m) (tilt c d p) (bend c d k p q)
      (flux c d k p q) (source c d k p q r z) := by
  refine ⟨ha,he,mul_nonneg (by norm_num) s.pos,b,w,l,s.combined.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg m]) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [s.pos]) (abs_nonneg _))

def test (a i r f g : ℝ) := a^2*(r-g)-i*f
def testSlope (a i j r f g h : ℝ) := a^2*(f-h)+i*(r-2*g)-j*f

/-- u is the material variation of the height. The two products on the
right are integrated by parts on the closed arc. -/
theorem by_parts (h₁ : u = -v+B) :
    a^2*(r*u+f*x) = bulk a i j r f g h A B + transfer a i f g h +
      ((i*f+a^2*g)*u+a^2*f*x) - (testSlope a i j r f g h*(h-A)+test a i r f g*v) := by
  unfold bulk transfer testSlope test
  rw [h₁]
  ring

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.squares
#print axioms MigrationGeometry.Carrier.RelativeGraph.Local.derivative_terms
#print axioms MigrationGeometry.Carrier.RelativeGraph.Local.coefficient_A
#print axioms MigrationGeometry.Carrier.RelativeGraph.Local.interaction
#print axioms MigrationGeometry.Carrier.RelativeGraph.Local.bulk_estimate
#print axioms MigrationGeometry.Carrier.RelativeGraph.enclose
#print axioms MigrationGeometry.Carrier.RelativeGraph.Local.rough
#print axioms MigrationGeometry.Carrier.RelativeGraph.Local.eliminate
#print axioms MigrationGeometry.Carrier.RelativeGraph.Local.density_loss
#print axioms MigrationGeometry.Carrier.RelativeGraph.Local.balance
#print axioms MigrationGeometry.Carrier.RelativeGraph.from_arc
#print axioms MigrationGeometry.Carrier.RelativeGraph.by_parts
