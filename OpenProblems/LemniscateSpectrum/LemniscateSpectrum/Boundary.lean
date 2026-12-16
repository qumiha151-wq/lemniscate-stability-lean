import LemniscateSpectrum.Evolution
import LemniscateSpectrum.Invariants
import LemniscateSpectrum.Quarter
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Continuous shooting on the unit circle and transversality of the neutral mode. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace Cell
variable {P : ℝ} (C : Cell P) (ζ w : ℂ) (H : ℝ → ℂ) (d : Data)

def initialData : Data :=
  Ring.inverse (C.gate ζ w) (d - (C.ivp w H 0).boundary P ζ)

/-- Solve the forced equation with prescribed derivative at zero and
three independent matching discrepancies. -/
def solve : Jet :=
  (C.ivp w 0 (C.initialData ζ w H d)).lin (C.ivp w H 0) 1 1

theorem solve_op (x : ℝ) :
    C.op (C.solve ζ w H d) x = w * (C.solve ζ w H d).f x + H x := by
  unfold solve
  rw [C.op_lin,ivp_op,ivp_op,Pi.zero_apply]
  simp only [Jet.lin];ring

variable {ζ w H}

theorem solve_smooth (ζ w : ℂ) (h : Continuous H) : (C.solve ζ w H d).Smooth :=
  (C.ivp_smooth _ _ continuous_zero).lin (C.ivp_smooth _ _ h) 1 1

theorem solve_edge (H : ℝ → ℂ) (u : ‖ζ‖ = 1) (hw : -(7/2) < w.re) :
    (C.solve ζ w H d).boundary P ζ = d := by
  rw [solve,Jet.boundary_lin,one_smul,one_smul,←gate_apply,initialData,C.reach u hw,
    sub_add_cancel]

variable {D : Type} [TopologicalSpace D]
  {z a : D → ℂ} {b : D → Data} {F : D → ℝ → ℂ}

theorem solve_family (hz : Continuous z) (ha : Continuous a)
    (hF : Continuous (Function.uncurry F)) (hb : Continuous b)
    (u : ∀ t, ‖z t‖ = 1) (hw : ∀ t, -(7/2) < (a t).re) :
    Jet.Family (fun t => C.solve (z t) (a t) (F t) (b t)) := by
  have p := C.family_ivp ha hF (continuous_const (y:=(0:Data)))
  have c := (C.inverse_cont hz ha u hw).clm_apply (hb.sub (p.edge P hz))
  exact (C.family_zero ha c).lin p continuous_const continuous_const

def kick (ζ : ℂ) : Jet := C.solve ζ 0 0 (0,0,1,-6)

theorem kick_ok (u : ‖ζ‖ = 1) : C.Kick ζ (C.kick ζ) := by
  have e := C.solve_edge (0,0,1,-6) 0 u (show -(7/2) < (0:ℂ).re by norm_num)
  change (C.kick ζ).boundary P ζ = _ at e
  simp only [Jet.boundary,Prod.mk.injEq] at e
  refine ⟨C.solve_smooth _ _ _ continuous_zero,?_,e.1,sub_eq_zero.mp e.2.1,?_,?_⟩
  · intro x _
    rw [kick,solve_op,Pi.zero_apply,add_zero]
  · simpa only [e.1,mul_zero,sub_zero] using e.2.2.1
  · exact (sub_eq_iff_eq_add.mp e.2.2.2).trans (by ring)

def stationary (ζ : ℂ) := C.combine ζ (C.kick ζ)

theorem stationary_ok (u : ‖ζ‖ = 1) : C.Shot ζ 0 (C.stationary ζ) :=
  (C.kick_ok u).shoot

theorem kick_family (hz : Continuous z) (u : ∀ t, ‖z t‖ = 1) :
    Jet.Family (fun t => C.kick (z t)) :=
  C.solve_family (F:=fun _ => 0) hz continuous_const continuous_zero continuous_const
    u (fun _ => by norm_num)

theorem stationary_family (hz : Continuous z) (u : ∀ t, ‖z t‖ = 1) :
    Jet.Family (fun t => C.stationary (z t)) :=
  (Jet.constant C.rotation_smooth).lin (C.kick_family hz u) continuous_const (hz.sub continuous_const)

end Cell

end

section

theorem phase_cont : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val

theorem phase_dense : Dense ({(1:Circle)}ᶜ : Set Circle) := by
  rw [dense_compl_singleton_iff_not_open]
  intro h
  have k : IsClopen ({(1:Circle)} : Set Circle) := ⟨isClosed_singleton,h⟩
  have a : (-1 : Circle) ∈ ({(1:Circle)} : Set Circle) := by
    rw [k.eq_univ (singleton_nonempty _)]
    trivial
  have b := congrArg (fun z : Circle => (z:ℂ)) (mem_singleton_iff.mp a)
  norm_num [Circle.coe_neg,Circle.coe_one] at b

theorem phase_ne {z : Circle} (h : z ≠ 1) : (z:ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr fun e => h (Circle.ext e)

theorem phase_sq {z : Circle} (h : z ≠ 1) : 0 < ‖(z:ℂ)-1‖^2 :=
  pow_pos (norm_pos_iff.mpr (phase_ne h)) _

namespace Profile.Paired
variable {P : ℝ} {Q : Profile P} (B : Paired Q)

def multiplier (z : Circle) := B.coefficient (Q.cell.kick z)

theorem jump_zero (z : Circle) :
    (Q.cell.stationary z).jump P z = (‖(z:ℂ)-1‖^2:ℝ) * B.multiplier z :=
  B.quadratic (Q.cell.kick_ok z.norm_coe) z.norm_coe

theorem multiplier_ne (z : Circle) : B.multiplier z ≠ 0 :=
  B.nonvanishing (Q.cell.kick_ok z.norm_coe) z.norm_coe

theorem multiplier_cont : Continuous B.multiplier := by
  have e := (Q.cell.kick_family phase_cont Circle.norm_coe).eval 0
  have f : Continuous (fun z : Circle => (Q.cell.kick z).f 0) := e.fst
  have y : Continuous (fun z : Circle => (Q.cell.kick z).y 0) := e.snd.fst
  have h : Continuous (fun z : Circle => (Q.cell.kick z).h 0) := e.snd.snd.fst
  have j : Continuous (fun z : Circle => (Q.cell.kick z).j 0) := e.snd.snd.snd
  unfold multiplier coefficient Jet.crest
  fun_prop

theorem multiplier_real (z : Circle) : (B.multiplier z).im = 0 := by
  let S := {u : Circle | (B.multiplier u).im = 0}
  have cl : IsClosed S := isClosed_eq (Complex.continuous_im.comp B.multiplier_cont) continuous_const
  have r : ({(1:Circle)}ᶜ : Set Circle) ⊆ S := by
    intro t ht
    have jp := Q.cell.stationary_ok t.norm_coe
    have v : Q.cell.Shot t ((0:ℝ):ℂ) (Q.cell.stationary t) := by simpa using jp
    have d := congrArg Complex.im (v.real_jump t.norm_coe (by norm_num))
    simp only [Complex.ofReal_im,B.jump_zero t,Complex.mul_im,Complex.ofReal_re,zero_mul,
      add_zero] at d
    exact (mul_eq_zero.mp d.symm).resolve_left (phase_sq (show t ≠ 1 from ht)).ne'
  exact closure_minimal r cl (phase_dense z)

theorem multiplier_pos (z : Circle) : 0 < (B.multiplier z).re := by
  have n := Q.opposite (Q.cell.stationary_ok (show ‖(-1:ℂ)‖ = 1 by norm_num))
  have k := B.jump_zero (-1)
  rw [Circle.coe_neg,Circle.coe_one] at k
  rw [k,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at n
  have p : 0 < (B.multiplier (-1)).re := pos_of_mul_pos_right n (sq_nonneg _)
  by_contra! h
  obtain ⟨u,e⟩ := intermediate_value_univ z (-1)
    (Complex.continuous_re.comp B.multiplier_cont) (show (0:ℝ) ∈ _ from ⟨h,p.le⟩)
  exact B.multiplier_ne u (Complex.ext e (B.multiplier_real u))

end Profile.Paired

end

section

namespace Cell
variable {P : ℝ} (C : Cell P) (z : Circle) (x : ℝ)

/-- Difference quotient of the normalized shot, defined even at x = 0. -/
def response : Jet := C.solve z x (C.stationary z).f 0

def probe : Jet := (C.stationary z).lin (C.response z x) 1 x

def slope : ℝ := ((C.response z x).jump P z).re

def delta : ℝ := ((C.probe z x).jump P z).re

variable {x}

theorem column (hx : -(7/2) < x) :
    C.Column z x 1 (C.stationary z) (C.response z x) := by
  have e := Jet.boundary_zero (C.solve_edge 0 (C.stationary z).f z.norm_coe
    (show -(7/2) < (x:ℂ).re from hx))
  refine ⟨C.solve_smooth _ _ _ (C.stationary_ok z.norm_coe).smooth.cf,e.2,e.1,?_⟩
  intro t _
  rw [response,C.solve_op,one_mul]

theorem probe_ok (hx : -(7/2) < x) : C.Shot z x (C.probe z x) := by
  have b := C.stationary_ok z.norm_coe
  have h := C.column z hx
  refine ⟨⟨b.smooth.lin h.smooth _ _,b.seam.lin h.seam _ _,?_⟩,?_⟩
  · intro t ht
    rw [probe,op_lin,b.eqn t ht,h.source t ht]
    simp only [Jet.lin];ring
  · simp [probe,Jet.lin,b.slope,h.slope]

theorem delta_identity (x : ℝ) :
    C.delta z x = ((C.stationary z).jump P z).re + x * C.slope z x := by
  simp only [delta,probe,Jet.jump_lin,one_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,slope]

theorem zero_iff (hx : -(7/2) < x) : C.delta z x = 0 ↔ C.Root z x := by
  have h := C.probe_ok z hx
  constructor
  · intro e
    refine ⟨_,h,?_⟩
    rw [← h.real_jump z.norm_coe hx]
    exact_mod_cast (show ((C.probe z x).jump P z).re = 0 from e)
  · rintro ⟨X,k,j⟩
    unfold delta
    rw [h.jump_unique k z.norm_coe hx,j,Complex.zero_re]

variable {D : Type} [TopologicalSpace D] {z : D → Circle} {a : D → ℝ}

theorem response_family (hz : Continuous z) (ha : Continuous a) (hw : ∀ t, -(7/2) < a t) :
    Jet.Family (fun t => C.response (z t) (a t)) := by
  have v := phase_cont.comp hz
  have k := C.stationary_family v (fun t => (z t).norm_coe)
  exact C.solve_family (F:=fun t => (C.stationary (z t)).f) v
    (Complex.continuous_ofReal.comp ha) k.values continuous_zero (fun t => (z t).norm_coe) hw

theorem slope_continuous (hz : Continuous z) (ha : Continuous a) (hw : ∀ t, -(7/2) < a t) :
    Continuous (fun t => C.slope (z t) (a t)) :=
  Complex.continuous_re.comp ((C.response_family hz ha hw).gap P (phase_cont.comp hz))

theorem delta_continuous (hz : Continuous z) (ha : Continuous a) (hw : ∀ t, -(7/2) < a t) :
    Continuous (fun t => C.delta (z t) (a t)) := by
  simp only [delta_identity]
  have v := phase_cont.comp hz
  have k := C.stationary_family v (fun t => (z t).norm_coe)
  exact (Complex.continuous_re.comp (k.gap P v)).add (ha.mul (C.slope_continuous hz ha hw))

end Cell

end

section

namespace Cell
variable {P : ℝ} {C : Cell P} {z : ℂ} {X Y : Jet}

theorem Column.symmetry (c : C.Column z 0 1 X Y) (s : C.Shot z 0 X) (u : ‖z‖ = 1) :
    (Y.jump P z).im = 0 := by
  have b := s.flip u
  rw [map_zero] at b
  have e := b.unique s u (by norm_num)
  let F := Jet.flip P z Y
  have sf : F.Smooth := c.smooth.flip _ _
  have mf : F.Matches P z := c.seam.flip u
  have fy : F.y 0 = 0 := by simp [F,Jet.flip,c.seam.m1,c.slope]
  let V := F.lin Y 1 (-1)
  have v : C.State z 0 V := by
    refine ⟨sf.lin c.smooth _ _,mf.lin c.seam _ _,?_⟩
    intro t ht
    have p : P-t ∈ Icc (0:ℝ) P := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have m : C.op F t = X.f t := by
      unfold F
      rw [C.flip_op,c.source _ p,zero_mul,one_mul,zero_add]
      exact (e t ht).1
    unfold V
    rw [C.op_lin,m,c.source _ ht];ring
  have k := v.trivial u (by norm_num) (by simp [V,Jet.lin,fy,c.slope])
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) P) : V.h t = 0 := (v.smooth.zero C.pos k t ht).2.2.1
  have a : V.jump P z = 0 := by
    rw [Jet.jump,d _ (right_mem_Icc.mpr C.pos.le),d _ (left_mem_Icc.mpr C.pos.le)]
    ring
  dsimp only [V,F] at a
  rw [Jet.jump_lin,Jet.jump_flip u,one_mul,neg_one_mul] at a
  have h := congrArg Complex.im a
  rw [Complex.add_im,Complex.conj_im,Complex.neg_im,Complex.zero_im] at h
  linarith

theorem Column.positive (c : C.Column z 0 1 X Y) (s : C.Shot z 0 X) (u : ‖z‖ = 1)
    (j : X.jump P z = 0) : 0 < (Y.jump P z).re := by
  have h := c.first s one_ne_zero u
  rw [one_mul,zero_add] at h
  have p := c.sign s one_ne_zero u j (by norm_num)
  rw [Complex.mul_re,c.symmetry s u,mul_zero,sub_zero,Complex.neg_re] at p
  exact pos_of_mul_pos_right p (by linarith)

theorem transverse (C : Cell P) : 0 < C.slope 1 0 := by
  have s := C.stationary_ok (Circle.norm_coe 1)
  have a : C.Column (1:Circle) 0 1 (C.stationary (1:Circle)) (C.response 1 0) := by
    simpa only [Complex.ofReal_zero] using C.column 1 (show -(7/2) < (0:ℝ) by norm_num)
  have j := s.jump_unique C.neutral.1 (Circle.norm_coe 1) (by norm_num)
  exact a.positive s (Circle.norm_coe 1) (j.trans C.neutral.2)

end Cell

end

section

namespace Profile
variable {P : ℝ} (Q : Profile P) (z : Circle)

/-- The bound is uniform in phase. -/
theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Circle, c * ‖(z:ℂ)-1‖^2 ≤
      ((Q.cell.stationary z).jump P z).re := by
  obtain ⟨B⟩ := Q.paired
  obtain ⟨u,_,h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (Complex.continuous_re.comp B.multiplier_cont).continuousOn
  refine ⟨_,B.multiplier_pos u,fun z => ?_⟩
  rw [B.jump_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_left (h (mem_univ z)) (sq_nonneg _)

theorem zero_root : Q.cell.Root z 0 ↔ z = 1 := by
  constructor
  · rintro ⟨X,s,h⟩
    have a := (Q.cell.stationary_ok z.norm_coe).jump_unique s z.norm_coe (by norm_num)
    obtain ⟨c,p,d⟩ := Q.lower
    have b := d z
    rw [a,h,Complex.zero_re] at b
    by_contra e
    exact (mul_pos p (phase_sq e)).not_ge b
  · rintro rfl
    exact ⟨_,Q.cell.neutral⟩

theorem upper {x : ℝ} (r : Q.cell.Root z x) : x ≤ 0 := by
  by_contra! h
  obtain ⟨X,s,j⟩ := r
  have t : Q.cell.Shot z ((0:ℝ):ℂ) (Q.cell.stationary z) := by
    simpa only [Complex.ofReal_zero] using Q.cell.stationary_ok z.norm_coe
  have m := s.left t z.norm_coe j (by norm_num) (by linarith) h
  obtain ⟨c,p,d⟩ := Q.lower
  exact m.not_ge ((mul_nonneg p.le (sq_nonneg _)).trans (d z))

theorem stable {w : ℂ} (r : Q.cell.Mode z w) :
    w.re < 0 ∨ (w = 0 ∧ z = 1) := by
  by_cases h : w.re < 0
  · exact Or.inl h
  have e := (Q.cell.root_iff z.norm_coe (show -(7/2) < w.re by linarith)).mpr r
  have t := e.real z.norm_coe (by linarith)
  have m : Q.cell.Root z w.re := t.symm ▸ e
  have n : w.re = 0 := le_antisymm (Q.upper z m) (not_lt.mp h)
  have p : w = 0 := by rw [← t,n,Complex.ofReal_zero]
  exact Or.inr ⟨p,(Q.zero_root z).mp (p ▸ e)⟩

end Profile

end

end LemniscateSpectrum
