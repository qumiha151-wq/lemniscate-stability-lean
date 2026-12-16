import LemniscateSpectrum.Geometry
import LemniscateSpectrum.Energy

/-! First variation of the normal graph equation in arclength coordinates. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace Graph

/-- Value and first variation at the reference graph. -/
structure Var (f : ℝ → ℝ) (a b : ℝ) : Prop where
  at_zero : f 0 = a
  deriv : HasDerivAt f b 0

namespace Var
variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem quad (a b c : ℝ) : Var (fun x => a+x*b+x^2*c) a b := by
  refine ⟨by ring,?_⟩
  have h := hasDerivAt_id' (0:ℝ)
  apply (((h.mul_const b).const_add a).add ((h.pow 2).mul_const c)).congr_deriv
  norm_num

theorem add (u : Var f a b) (v : Var g c d) :
    Var (fun x => f x + g x) (a+c) (b+d) :=
  ⟨by rw [u.at_zero,v.at_zero],u.deriv.add v.deriv⟩

theorem sub (u : Var f a b) (v : Var g c d) :
    Var (fun x => f x - g x) (a-c) (b-d) :=
  ⟨by rw [u.at_zero,v.at_zero],u.deriv.sub v.deriv⟩

theorem mul (u : Var f a b) (v : Var g c d) :
    Var (fun x => f x * g x) (a*c) (b*c + a*d) := by
  refine ⟨by rw [u.at_zero,v.at_zero],?_⟩
  apply (u.deriv.mul v.deriv).congr_deriv
  rw [u.at_zero,v.at_zero]

theorem pow (u : Var f a b) (n : ℕ) :
    Var (fun x => f x^n) (a^n) ((n:ℝ)*a^(n-1)*b) := by
  refine ⟨by rw [u.at_zero],?_⟩
  apply (u.deriv.pow n).congr_deriv
  rw [u.at_zero]

theorem scale (u : Var f a b) (c : ℝ) : Var (fun x => c*f x) (c*a) (c*b) :=
  ⟨by rw [u.at_zero],u.deriv.const_mul _⟩

theorem div (u : Var f a b) (v : Var g c d) (h : c ≠ 0) :
    Var (fun x => f x / g x) (a/c) ((b*c-a*d)/c^2) := by
  refine ⟨by rw [u.at_zero,v.at_zero],?_⟩
  apply (u.deriv.div v.deriv (by rw [v.at_zero];exact h)).congr_deriv
  rw [u.at_zero,v.at_zero]

end Var
end Graph

end

section

namespace Graph

/-- Normal graph law in a reference arclength frame. Here g = speed²,
(u,v) = (g',g''), (n,j,l) = (n,n',n''), n = speed³ times
curvature, H = speed times normal support. -/
def speed (a g u v n j l H : ℝ) :=
  (-1 : ℝ) * (l/g^2 - (7*j*u + 3*n*v)/(2*g^3) +
    (9*n*u^2 + n^3)/(2*g^4) + (15/2)*H) / a

/-- This formula is independent of the curve being varied. -/
def normal (k k₁ k₂ b f v u l : ℝ) :=
  -(l + 5/2*k^2*u + (5*k*k₁-15/2*b)*v + (3*k₁^2+4*k*k₂+3/2*k^4+15/2)*f)

theorem speed_deriv {a g g₁ g₂ n n₁ n₂ H : ℝ → ℝ} {k k₁ k₂ b h f v u w l : ℝ}
    (ha : Var a 1 (-k*f))
    (hg : Var g 1 (-2*k*f))
    (hu : Var g₁ 0 (-2*(k₁*f+k*v)))
    (hv : Var g₂ 0 (-2*(k₂*f+2*k₁*v+k*u)))
    (hn : Var n k (u-2*k^2*f))
    (hj : Var n₁ k₁ (w-4*k*k₁*f-2*k^2*v))
    (hl : Var n₂ k₂ (l-4*(k₁^2+k*k₂)*f-8*k*k₁*v-2*k^2*u))
    (hb : Var H h (f-k*f*h-b*v)) :
    HasDerivAt (fun e => speed (a e) (g e) (g₁ e) (g₂ e) (n e) (n₁ e) (n₂ e) (H e))
      (normal k k₁ k₂ b f v u l) 0 := by
  have s := hl.div (hg.pow 2) (by norm_num)
  have t := (((hj.scale 7).mul hu).add ((hn.scale 3).mul hv)).div
    ((hg.pow 3).scale 2) (by norm_num)
  have r := (((hn.scale 9).mul (hu.pow 2)).add (hn.pow 3)).div
    ((hg.pow 4).scale 2) (by norm_num)
  have z := (((((s.sub t).add r).add (hb.scale (15/2))).scale (-1)).div ha one_ne_zero).deriv
  apply z.congr_deriv
  norm_num [normal]
  ring

end Graph

end

section

namespace Graph

/-- A scalar and its first two arclength derivatives at a point. -/
structure Two where
  x : ℝ
  y : ℝ
  z : ℝ

def prod (f g : Two) : Two :=
  ⟨f.x*g.x, f.y*g.x+f.x*g.y, f.z*g.x+2*f.y*g.y+f.x*g.z⟩

def add (f g : Two) : Two := ⟨f.x+g.x,f.y+g.y,f.z+g.z⟩
def sub (f g : Two) : Two := ⟨f.x-g.x,f.y-g.y,f.z-g.z⟩
def poly (a b c e : ℝ) := a+e*b+e^2*c

/-- G and N are the quadratic remainders in speed² and in signed curvature
times speed³. Their actual values are immaterial to first variation. -/
def expression (k k₁ k₂ b h f v u w l : ℝ) (G N : Two) (e : ℝ) :=
  speed (poly 1 (-k*f) 0 e)
    (poly 1 (-2*k*f) G.x e)
    (poly 0 (-2*(k₁*f+k*v)) G.y e)
    (poly 0 (-2*(k₂*f+2*k₁*v+k*u)) G.z e)
    (poly k (u-2*k^2*f) N.x e)
    (poly k₁ (w-4*k*k₁*f-2*k^2*v) N.y e)
    (poly k₂ (l-4*(k₁^2+k*k₂)*f-8*k*k₁*v-2*k^2*u) N.z e)
    (poly h (f-k*f*h-b*v) (-k*f^2) e)

theorem first (k k₁ k₂ b h f v u w l : ℝ) (G N : Two) :
    HasDerivAt (expression k k₁ k₂ b h f v u w l G N) (normal k k₁ k₂ b f v u l) 0 :=
  speed_deriv (Var.quad _ _ 0) (Var.quad _ _ G.x) (Var.quad _ _ G.y)
    (Var.quad _ _ G.z) (Var.quad _ _ N.x) (Var.quad _ _ N.y) (Var.quad _ _ N.z)
    (Var.quad h (f-k*f*h-b*v) (-k*f^2))

/-- For the graph β+e f ν, write B=k f. Then
G=B²+(f')² and N=k G+f' B'-B f''. -/
def rhs (k k₁ k₂ k₃ b h f v u w l : ℝ) : ℝ → ℝ :=
  let K : Two := ⟨k,k₁,k₂⟩
  let B := prod K ⟨f,v,u⟩
  let B' : Two := ⟨B.y,B.z,k₃*f+3*k₂*v+3*k₁*u+k*w⟩
  let V : Two := ⟨v,u,w⟩
  let G := add (prod B B) (prod V V)
  let N := sub (add (prod K G) (prod V B')) (prod B ⟨u,w,l⟩)
  expression k k₁ k₂ b h f v u w l G N

theorem linearization (k k₁ k₂ k₃ b h f v u w l : ℝ) :
    HasDerivAt (rhs k k₁ k₂ k₃ b h f v u w l) (normal k k₁ k₂ b f v u l) 0 := by
  unfold rhs
  exact first _ _ _ _ _ _ _ _ _ _ _ _

end Graph

end

section

namespace Graph

/-- Direct evaluation in the Frenet frame. The two components of the
velocity vector are A and V. The signed curvature numerator is
k (A²+V²) + A V' - V A'. Products take two spatial derivatives. -/
def direct (k k₁ k₂ k₃ b h f v u w l e : ℝ) : ℝ :=
  let K : Two := ⟨k,k₁,k₂⟩
  let B := prod K ⟨f,v,u⟩
  let A : Two := ⟨1-e*B.x,-e*B.y,-e*B.z⟩
  let A' : Two := ⟨A.y,A.z,-e*(k₃*f+3*k₂*v+3*k₁*u+k*w)⟩
  let V : Two := ⟨e*v,e*u,e*w⟩
  let U : Two := ⟨e*u,e*w,e*l⟩
  let G := add (prod A A) (prod V V)
  let N := add (prod K G) (sub (prod A U) (prod V A'))
  speed A.x G.x G.y G.z N.x N.y N.z (A.x*(h+e*f)-b*V.x)

theorem direct_eq (k k₁ k₂ k₃ b h f v u w l : ℝ) :
    direct k k₁ k₂ k₃ b h f v u w l = rhs k k₁ k₂ k₃ b h f v u w l := by
  funext e
  simp only [direct,rhs,expression]
  congr 1 <;> simp only [prod,add,sub,poly] <;> ring

theorem direct_derivative (k k₁ k₂ k₃ b h f v u w l : ℝ) :
    HasDerivAt (direct k k₁ k₂ k₃ b h f v u w l) (normal k k₁ k₂ b f v u l) 0 := by
  rw [direct_eq]
  exact linearization _ _ _ _ _ _ _ _ _ _ _

end Graph

end

section

namespace Bernoulli
variable (x f y h j l : ℝ)

/-- A graph is varied in a direction with x-jet (f,y,h,j,l). The slopes
inserted in the arclength formula use ∂s=√2 ∂x. -/
def graph : ℝ → ℝ :=
  Graph.direct (3*q x) (6*d*p x) (-6*q x^3) (-36*d*q x^2*p x)
    (X x*T x+Y x*S x) (-X x*S x+Y x*T x)
    f (2*d*y) (2*h) (4*d*j) (4*l)

theorem graph_deriv : HasDerivAt (graph x f y h j l) (profile.cell.realOp x f y h l) 0 := by
  unfold graph
  apply (Graph.direct_derivative _ _ _ _ _ _ _ _ _ _ _).congr_deriv
  rw [along]
  simp only [Graph.normal,Cell.realOp,Profile.cell,profile]
  linear_combination -(150*q x*p x*y+108*p x^2*f)*d_sq - 27*f*energy x

theorem graph_value : graph x f y h j l 0 = 0 := by
  unfold graph
  rw [Graph.direct_eq]
  simp only [Graph.rhs,Graph.expression,Graph.poly,Graph.speed,zero_mul,add_zero]
  linear_combination -stationary x

theorem complexification (J : Jet) :
    HasDerivAt (graph x (J.f x).re (J.y x).re (J.h x).re (J.j x).re (J.l x).re)
      (profile.cell.op J x).re 0 ∧
    HasDerivAt (graph x (J.f x).im (J.y x).im (J.h x).im (J.j x).im (J.l x).im)
      (profile.cell.op J x).im 0 := by
  rw [(profile.cell.components J x).1,(profile.cell.components J x).2]
  exact ⟨graph_deriv _ _ _ _ _ _,graph_deriv _ _ _ _ _ _⟩

end Bernoulli

end

end LemniscateSpectrum
