import Migration.Density.Cubic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Migration.Density.Shooting

/-! Reflection and two-sided derivatives at both endpoints. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

/-- Reflection in the vertical axis with multiplier k=±1. -/
structure Parity (k : ℂ) (f : ℝ → ℂ) : Prop where
  per : Function.Periodic f (2*π)
  flip : ∀ x, f (π-x)=k*f x

namespace Parity

variable {f g : ℝ → ℂ} {k : ℂ}

def extend (k : ℂ) (f : ℝ → ℂ) (x : ℝ) :=
  if 0≤cos x then f (arcsin (sin x)) else k*f (arcsin (sin x))

abbrev middle := Icc (-(π/2)) (π/2)

theorem inside (k : ℂ) (f : ℝ → ℂ) {x : ℝ} (h : x∈middle) :
    extend k f x = f x := by
  rw [extend,if_pos (cos_nonneg_of_mem_Icc h),arcsin_sin' h]

theorem extend_has (kk : k*k=1) (lo : k*f (-(π/2))=f (-(π/2))) (hi : k*f (π/2)=f (π/2)) :
    Parity k (extend k f) := by
  constructor
  · intro x
    simp only [extend,cos_periodic x,sin_periodic x]
  intro x
  simp only [extend,sin_pi_sub,cos_pi_sub]
  rcases lt_trichotomy (cos x) 0 with h|h|h
  · rw [if_pos (neg_nonneg.mpr h.le),if_neg (not_le.mpr h),←mul_assoc,kk,one_mul]
  · rw [h,neg_zero,if_pos le_rfl]
    rcases cos_eq_zero_iff_sin_eq.mp h with u|u
    · rw [u,arcsin_one,hi]
    · rw [u,arcsin_neg_one,lo]
  · rw [if_neg (not_le.mpr (neg_neg_of_pos h)),if_pos h.le]

theorem extend_even (f : ℝ → ℂ) : Parity 1 (extend 1 f) :=
  extend_has (one_mul _) (one_mul _) (one_mul _)

theorem extend_odd (lo : f (-(π/2))=0) (hi : f (π/2)=0) : Parity (-1) (extend (-1) f) :=
  extend_has (by norm_num) (by simp [lo]) (by simp [hi])

theorem even_cont (h : Continuous f) : Continuous (extend 1 f) := by
  have eq : extend 1 f=fun x => f (arcsin (sin x)) := by
    funext x
    simp [extend]
  rw [eq]
  exact h.comp (Real.continuous_arcsin.comp continuous_sin)

theorem other (h : Parity k f) (x : ℝ) : f (-π-x)=k*f x := by
  rw [show -π-x=π-x-2*π by ring,h.per.sub_eq,h.flip]

theorem reduce (x : ℝ) : ∃ n : ℤ, x-n • (2*π)∈middle ∨ π-(x-n • (2*π))∈middle := by
  obtain ⟨n,hn⟩ := Circle.reduce (show 0<2*π by positivity) (x+π/2)
  refine ⟨n,?_⟩
  rcases le_total (x-n • (2*π)) (π/2) with a|a
  · exact Or.inl ⟨by linarith [hn.1],a⟩
  · exact Or.inr ⟨by linarith [hn.2],by linarith⟩

theorem determine (p : Parity k f) (q : Parity k g)
    (e : ∀ x ∈ middle, f x=g x) (x : ℝ) : f x=g x := by
  obtain ⟨n,h⟩ := reduce x
  rw [←p.per.sub_zsmul_eq n,←q.per.sub_zsmul_eq n]
  rcases h with a|a
  · exact e _ a
  · have j := e _ a
    rw [←sub_sub_cancel π (x-n • (2*π)),p.flip,q.flip,j]
end Parity

end

section

open Real
namespace Parity

variable {f g : ℝ → ℂ} {k : ℂ}

/-- Reflection of a one-sided derivative. -/
theorem reflect {a x : ℝ} {s : Set ℝ}
    (u : ∀ t, f (a-t) = k*f t) (v : ∀ t, g (a-t) = -k*g t)
    (d : HasDerivWithinAt f (g (a-x)) s (a-x)) :
    HasDerivWithinAt f (g x) {t | a-t ∈ s} x := by
  have l : HasDerivAt (fun t => a-t) (-1) x :=
    (hasDerivAt_id' x).const_sub a
  have h := d.scomp x (l.hasDerivWithinAt (s:={t | a-t ∈ s})) (fun _ he => he)
  have e := h.const_mul k
  convert e using 1 <;> try rfl
  · funext t
    change f t=k*f (a-t)
    rw [←u, sub_sub_cancel]
  · rw [neg_one_smul,mul_neg,←neg_mul,←v,sub_sub_cancel]

theorem middle_deriv (p : Parity k f) (q : Parity (-k) g)
    (d : ∀ x ∈ middle, HasDerivWithinAt f (g x) middle x) (x : ℝ) (hx : x∈middle) :
    HasDerivAt f (g x) x := by
  rcases (show -(π/2)≤x from hx.1).eq_or_lt with a|l
  · subst x
    have b : -π- -(π/2) ∈ middle := by rw [show -π- -(π/2) = -(π/2) by ring]; exact hx
    apply ((d _ hx).union (reflect p.other q.other (d _ b))).hasDerivAt
    apply mem_of_superset (Icc_mem_nhds (show -π< -(π/2) by linarith [pi_pos])
      (show -(π/2)<0 by linarith [pi_pos]))
    intro t ht
    rcases le_total (-(π/2)) t with e|e
    · exact Or.inl ⟨e,by linarith [ht.2,pi_pos]⟩
    · exact Or.inr ⟨by linarith,by linarith [ht.1,pi_pos]⟩
  rcases (show x≤π/2 from hx.2).eq_or_lt with a|r
  · subst x
    have b : π-π/2∈ middle := by rw [show π-π/2=π/2 by ring];exact hx
    apply ((d _ hx).union (reflect p.flip q.flip (d _ b))).hasDerivAt
    apply mem_of_superset (Icc_mem_nhds pi_div_two_pos
      (show π/2<π by linarith [pi_pos]))
    intro t ht
    rcases le_total t (π/2) with e|e
    · exact Or.inl ⟨by linarith [ht.1,pi_pos],e⟩
    · exact Or.inr ⟨by linarith [ht.2,pi_pos],by linarith⟩
  exact (d _ hx).hasDerivAt (Icc_mem_nhds l r)

theorem derive (p : Parity k f) (q : Parity (-k) g)
    (d : ∀ x ∈ middle, HasDerivWithinAt f (g x) middle x) (x : ℝ) :
    HasDerivAt f (g x) x := by
  obtain ⟨n,h⟩ := reduce x
  have i : HasDerivAt f (g (x-n • (2*π))) (x-n • (2*π)) := by
    rcases h with b|b
    · exact middle_deriv p q d _ b
    · have j := reflect p.flip q.flip (s:=univ)
        (middle_deriv p q d _ b).hasDerivWithinAt
      exact j.hasDerivAt (by simp)
  have a := i.scomp x ((hasDerivAt_id' x).sub_const (n • (2*π)))
  convert a using 1 <;> try rfl
  · funext t
    exact (p.per.sub_zsmul_eq n).symm
  · rw [one_smul,q.per.sub_zsmul_eq]

end Parity

end

section

open Real

structure Chart.Symmetric (w : Chart) : Prop where
  pg : Parity 1 w.G
  pj : Parity (-1) w.J
  pp : Parity 1 w.P

namespace Piece
open Parity
variable {w : Chart} {l : ℂ} (f : Piece w l)

def Y := extend 1 f.y
def Z := extend (-1) f.z
def B := extend 1 f.b
def R := extend 1 f.r
def L := extend (-1) f.I

theorem py : Parity 1 f.Y := extend_even _
theorem pb : Parity 1 f.B := extend_even _
theorem pr : Parity 1 f.R := extend_even _

theorem pz (h : f.edge=0) : Parity (-1) f.Z := by
  have e : f.z (-(π/2))=0 ∧ f.z (π/2)=0 ∧ f.I (-(π/2))=0 ∧ f.I (π/2)=0 := by
    simpa only [edge,Prod.mk_eq_zero] using h
  exact extend_odd e.1 e.2.1

theorem pl (h : f.edge=0) : Parity (-1) f.L := by
  have e : f.z (-(π/2))=0 ∧ f.z (π/2)=0 ∧ f.I (-(π/2))=0 ∧ f.I (π/2)=0 := by
    simpa only [edge,Prod.mk_eq_zero] using h
  exact extend_odd e.2.2.1 e.2.2.2

theorem trace_all (x : ℝ) : f.B x=f.a+si x*f.R x := by
  have r : Parity 1 (fun t => f.a+si t*f.R t) := by
    constructor
    · intro t
      simp only [si,sin_periodic t,f.pr.per t]
    intro t
    simp only [si,sin_pi_sub,f.pr.flip,one_mul]
  apply f.pb.determine r _ x
  intro t ht
  simp only [B,R,inside _ _ ht,f.trace t]

def dzAll (x : ℝ) := 2*w.d*f.R x+l*w.G x-(w.om+1)*f.Y x
def dbAll (x : ℝ) := (f.L x+l*w.J x)/wm w.d x-2*co x*f.R x
def diAll (x : ℝ) := w.om*(wm w.d x*f.B x+2*w.d*co x*f.Z x+l*w.P x)

theorem p_dz (sw : w.Symmetric) : Parity (-(-1)) f.dzAll := by
  constructor
  · intro x
    simp only [dzAll,f.pr.per x,sw.pg.per x,f.py.per x]
  intro x
  simp only [dzAll,f.pr.flip,sw.pg.flip,f.py.flip,neg_neg,one_mul]

theorem p_db (sw : w.Symmetric) (h : f.edge=0) : Parity (-1) f.dbAll := by
  constructor
  · intro x
    simp only [dbAll,(f.pl h).per x,sw.pj.per x,wm,si,co,sin_periodic x,cos_periodic x,f.pr.per x]
  intro x
  simp only [dbAll,(f.pl h).flip,sw.pj.flip,wm,si,co,sin_pi_sub,cos_pi_sub,f.pr.flip,
    Complex.ofReal_neg]
  ring

theorem p_di (sw : w.Symmetric) (h : f.edge=0) : Parity (-(-1)) f.diAll := by
  constructor
  · intro x
    simp only [diAll,(f.pz h).per x,sw.pp.per x,wm,si,co,sin_periodic x,cos_periodic x,f.pb.per x]
  intro x
  simp only [diAll,(f.pz h).flip,sw.pp.flip,wm,si,co,sin_pi_sub,cos_pi_sub,f.pb.flip,
    Complex.ofReal_neg]
  ring

end Piece

end

section

open Real

namespace Parity

theorem mirror {g f : ℝ → ℂ} {k : ℂ}
    (p : Parity k (extend k f)) (q : Parity (-k) g)
    (d : ∀ x ∈ middle, HasDerivAt f (g x) x) :
    ∀ x, HasDerivAt (extend k f) (g x) x := by
  apply derive p q
  exact fun x h => (d x h).hasDerivWithinAt.congr_of_mem (fun _ r => inside k f r) h
end Parity

namespace Piece
open Parity
variable {w : Chart} {l : ℂ} (f : Piece w l) (sw : w.Symmetric) (h : f.edge=0)

include sw h in
theorem extend_piece :
    (∀ x, HasDerivAt f.Y (f.Z x) x) ∧
    (∀ x, HasDerivAt f.Z (f.dzAll x) x) ∧
    (∀ x, HasDerivAt f.B (f.dbAll x) x) ∧
    (∀ x, HasDerivAt f.L (f.diAll x) x) := by
  refine ⟨mirror f.py (f.pz h) ?_,mirror (f.pz h) (f.p_dz sw) ?_,
    mirror f.pb (f.p_db sw h) ?_,mirror (f.pl h) (f.p_di sw h) ?_⟩
  · intro x hx
    rw [Z,inside _ _ hx]
    exact f.dy x (abs_le.mpr hx)
  · intro x hx
    simp only [dzAll,R,Y,inside _ _ hx]
    exact f.dz x (abs_le.mpr hx)
  · intro x hx
    simp only [dbAll,R,L,inside _ _ hx]
    exact f.db x (abs_le.mpr hx)
  · intro x hx
    simp only [diAll,B,Z,inside _ _ hx]
    exact f.di x (abs_le.mpr hx)

theorem om_nz (w : Chart) : w.om≠0 := by
  intro e
  have a := w.shift
  rw [e,Complex.zero_re] at a
  norm_num at a

theorem shift_nz (w : Chart) : w.om+4≠0 := by
  intro e
  have a := congrArg Complex.re e
  rw [Complex.add_re,w.shift,Complex.re_ofNat,Complex.zero_re] at a
  norm_num at a

/-- Reflection gives a two-sided solution, including the endpoints and the two turns. -/
def whole (sw : w.Symmetric) (h : f.edge=0) : Phase where
  d := w.d
  om := w.om
  a := f.a
  A := 2*f.a/(w.om+4)
  y := f.Y
  z := f.Z
  I := f.L
  b := f.B
  r := f.R
  G := fun x => l*w.G x
  J := fun x => l*w.J x
  P := fun x => l*w.P x
  pos := w.positive
  small := w.thin
  freq := om_nz w
  shift := mul_div_cancel₀ _ (shift_nz w)
  trace := f.trace_all
  dy := (f.extend_piece sw h).1
  dz := (f.extend_piece sw h).2.1
  db := (f.extend_piece sw h).2.2.1
  di := (f.extend_piece sw h).2.2.2

end Piece

end

end MigrationGeometry.Density
