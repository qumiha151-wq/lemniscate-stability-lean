import SolitonClassification.Excess.CommonQuarter

/-! # A common pair of cuts at the boundary scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

def mesh (p : Profile) := (raise p)⁻¹

theorem raise_pos (p : Profile) : 0<raise p := Real.rpow_pos_of_pos p.Ap _
theorem mesh_pos (p : Profile) : 0<mesh p := inv_pos.mpr (raise_pos p)

theorem raise_cube (p : Profile) : raise p^3=p.A^2 := by
  rw [raise,←Real.rpow_mul_natCast p.Ap.le,show (2:ℝ)/3*↑(3:ℕ)=↑(2:ℕ) by norm_num,
    Real.rpow_natCast]

theorem mesh_cube (p : Profile) : mesh p^3=(p.A^2)⁻¹ := by
  rw [mesh,inv_pow,raise_cube]

theorem beat_eq (p : Profile) (i : e^2=1) (l : 0<κ) (h : κ≤1) :
    beat (dial p i l h)=(√2*omega0)*mesh p^3 := by
  rw [mesh_cube,←div_eq_mul_inv]
  rfl

structure Stage (p : Profile) (C : ℝ) : Prop where
  accuracy : ∃ M, Accuracy M ∧ M*(√2*omega0)≤C
  place : placeBound≤C
  spin : 2*|p.b| *placeBound≤C*mesh p
  fine : 100*C*mesh p<1

namespace Stage
variable (f : Stage p C)
include f

theorem large : 1≤C := place_large.trans f.place
theorem cp : 0<C := zero_lt_one.trans_le f.large
theorem small : mesh p<1 := by
  linarith only [f.fine,mul_le_mul_of_nonneg_right f.large (mesh_pos p).le]

theorem speed : |p.b|≤C*mesh p := by
  linarith only [f.spin,mul_le_mul_of_nonneg_left place_large (abs_nonneg p.b),abs_nonneg p.b]

def side (i : e^2=1) := dial p i (mesh_pos p) f.small.le

theorem start (i : e^2=1) : (f.side i).U 0=(e:ℂ)*initial p := start_dial p i _ _
theorem cap (i : e^2=1) (x : ℝ) : ‖(f.side i).U x‖≤C :=
  (place_bound p i _ _ x).trans f.place
theorem budget (i : e^2=1) :
    ∃ M, Accuracy M ∧ M*beat (f.side i)≤C*mesh p^3 := by
  obtain ⟨M,h,b⟩ := f.accuracy
  refine ⟨M,h,?_⟩
  rw [side,beat_eq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right b (pow_nonneg (mesh_pos p).le _)
end Stage

end

/-! ## Control the real part in both directions and extend to the same endpoint -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

namespace Stage
variable (f : Stage p C)
include f

theorem coarse (i : e^2=1) : Coarse (f.side i) C (mesh p) := by
  refine ⟨limited p i _ _,f.large,rfl,f.fine,f.cap i,?_⟩
  intro X h t x j
  obtain ⟨M,w,l⟩ := f.budget i
  obtain ⟨a,b⟩ := w.compare h t (peak_free p i _ _ X) x j
  have q := cos_plus j.1 (j.2.trans_lt h.small)
  refine ⟨a.trans (add_le_add ?_ (div_le_div_of_nonneg_right l (by positivity))),
    b.trans (add_le_add ?_ (div_le_div_of_nonneg_right l q.le))⟩
  · linarith only [mul_le_mul_of_nonneg_right f.spin j.1]
  · linarith only [f.spin]

theorem real_bound : |(initial p).re|≤7*C*mesh p := by
  have a := (f.coarse (e:=1) (by norm_num)).one_side
  have b := (f.coarse (e:= -1) (by norm_num)).one_side
  rw [f.start] at a b
  simp only [Complex.ofReal_neg,Complex.ofReal_one,one_mul,neg_mul,Complex.neg_re,neg_neg] at a b
  exact abs_le.mpr ⟨by linarith only [a],b⟩

theorem real_side (i : e^2=1) : |((f.side i).U 0).re|≤7*C*mesh p := by
  rw [f.start]
  rcases cases_sign i with rfl|rfl <;> simpa using f.real_bound

theorem core (i : e^2=1) (t : X<π/2) (k : 30*C*mesh p≤cos X) :
    Central (f.side i) X :=
  (f.coarse i).extend t k ((le_abs_self _).trans (f.real_side i))

theorem guard (t : X<π/2) (k : 30*C*mesh p≤cos X) (i : x ∈ Icc 0 X) :
    mesh p≤cos x := by
  linarith only [k,cos_fall t i,mul_le_mul_of_nonneg_right f.large (mesh_pos p).le,mesh_pos p]

theorem basic (i : e^2=1) (t : X<π/2) (k : 30*C*mesh p≤cos X)
    (l : 0<X) (j : x ∈ Icc 0 X) :
    let d := f.side i
    ‖d.V x-vel0 (d.U 0) x‖≤5*C*mesh p ∧ ‖d.U x-pos0 (d.U 0) x‖≤9*C*mesh p :=
  (f.coarse i).basic (f.core i t k) l j (f.guard t k j)

end Stage

end

/-! ## A common cut on the two sides of a stress peak -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

def stopAngle (p : Profile) (C : ℝ) := arccos (30*C*mesh p)

namespace Stage
variable (f : Stage p C)
include f

theorem angle_pos : 0<stopAngle p C := by
  apply Real.arccos_pos.mpr
  linarith only [f.fine]

theorem angle_lt : stopAngle p C<π/2 := by
  have r := f.cp
  have s := mesh_pos p
  apply Real.arccos_lt_pi_div_two.mpr
  positivity

theorem stop_cos : cos (stopAngle p C)=30*C*mesh p := by
  apply Real.cos_arccos
  · have r := f.cp
    have s := mesh_pos p
    linarith only [show 0<30*C*mesh p by positivity]
  · exact (Real.arccos_pos.mp f.angle_pos).le

theorem central (i : e^2=1) : Central (f.side i) (stopAngle p C) :=
  f.core i f.angle_lt f.stop_cos.ge

theorem room (j : x ∈ Icc 0 (stopAngle p C)) : 30*C*mesh p≤cos x :=
  f.stop_cos.ge.trans (cos_fall f.angle_lt j)

theorem cosine (j : x ∈ Icc 0 (stopAngle p C)) : mesh p≤cos x :=
  f.guard f.angle_lt f.stop_cos.ge j

end Stage

structure Narrow (p : Profile) (C : ℝ) : Prop extends Stage p C where
  height : |(initial p).im|≤C*mesh p

namespace Narrow
variable (f : Narrow p C)
include f

theorem initial_norm (i : e^2=1) : ‖(f.side i).U 0‖≤8*C*mesh p := by
  rw [f.start,norm_mul,Complex.norm_real,Real.norm_eq_abs,show |e|=1 by
      rcases cases_sign i with rfl | rfl <;> norm_num,one_mul]
  linarith only [Complex.norm_le_abs_re_add_abs_im (initial p),f.real_bound,f.height]

theorem crude (i : e^2=1) (j : x ∈ Icc 0 (stopAngle p C)) :
    ‖(f.side i).U x-(sin x:ℂ)‖≤17*C*mesh p ∧
    ‖(f.side i).V x-(cos x:ℂ)‖≤13*C*mesh p := by
  obtain ⟨a,b⟩ := f.basic i f.angle_lt f.stop_cos.ge f.angle_pos j
  have u := (pos0_near _ x).trans (f.initial_norm i)
  have v := (vel0_near _ x).trans (f.initial_norm i)
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ (pos0 _ x) _).trans
      ((add_le_add b u).trans_eq (by ring)),
    (norm_sub_le_norm_sub_add_norm_sub _ (vel0 _ x) _).trans
      ((add_le_add a v).trans_eq (by ring))⟩

end Narrow

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Stage.budget
#print axioms ClosedSimilarity.Limits.Excess.Stage.real_bound
#print axioms ClosedSimilarity.Limits.Excess.Stage.core
#print axioms ClosedSimilarity.Limits.Excess.Stage.basic
#print axioms ClosedSimilarity.Limits.Excess.Stage.central
#print axioms ClosedSimilarity.Limits.Excess.Narrow.crude
