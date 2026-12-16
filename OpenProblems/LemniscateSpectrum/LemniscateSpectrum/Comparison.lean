import LemniscateSpectrum.Energy

/-! Rank-one normalization, reflection and comparison of two shots. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace Cell
variable {P : ℝ} (C : Cell P)

def Equation (X : Jet) (w : ℂ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) P, C.op X x = w * X.f x

structure State (ζ w : ℂ) (X : Jet) : Prop where
  smooth : X.Smooth
  seam : X.Matches P ζ
  eqn : C.Equation X w

structure Shot (ζ w : ℂ) (X : Jet) : Prop extends C.State ζ w X where
  slope : X.y 0 = 1

def Root (ζ w : ℂ) : Prop :=
  ∃ X : Jet, C.Shot ζ w X ∧ X.jump P ζ = 0

def Mode (ζ w : ℂ) : Prop :=
  ∃ X : Jet, C.State ζ w X ∧ X.jump P ζ = 0 ∧ X.Nonzero P

variable {C} {ζ w : ℂ} {X Y : Jet}

theorem State.lin (s : C.State ζ w X) (t : C.State ζ w Y) (a b : ℂ) :
    C.State ζ w (X.lin Y a b) := by
  refine ⟨s.smooth.lin t.smooth a b,s.seam.lin t.seam a b,fun x hx => ?_⟩
  rw [C.op_lin,s.eqn x hx,t.eqn x hx]
  simp only [Jet.lin]
  ring

theorem State.pairing (s : C.State ζ w X) :
    pair P X.f (C.op X) = w * ↑(mass P X.f) := by
  rw [← pair_self]
  have e : EqOn (C.op X) (fun x => w * X.f x + 0 * X.f x) (Icc 0 P) := by
    intro x hx; simp only [s.eqn x hx, zero_mul, add_zero]
  rw [pair_congr C.pos e, pair_right P s.smooth.cf s.smooth.cf s.smooth.cf,zero_mul,add_zero]

theorem State.trivial (s : C.State ζ w X) (unit : ‖ζ‖ = 1) (hw : -(7/2) < w.re)
    (d : X.y 0 = 0) : ¬ X.Nonzero P := by
  intro p
  have h := C.pinned unit s.seam s.smooth d
  rw [s.pairing,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hw (mass_pos C.pos s.smooth.cf p))) h

theorem State.normalize (s : C.State ζ w X) (unit : ‖ζ‖ = 1) (hw : -(7/2) < w.re)
    (p : X.Nonzero P) : C.Shot ζ w (X.lin X (X.y 0)⁻¹ 0) := by
  refine ⟨s.lin s _ _,?_⟩
  simp only [Jet.lin,zero_mul,add_zero]
  exact inv_mul_cancel₀ fun h => s.trivial unit hw h p

theorem Shot.nz (s : C.Shot ζ w X) : X.Nonzero P := by
  by_contra h
  have e := (s.smooth.zero C.pos h 0 (left_mem_Icc.mpr C.pos.le)).2.1
  exact one_ne_zero (s.slope.symm.trans e)

theorem Shot.mass_pos (s : C.Shot ζ w X) : 0 < mass P X.f :=
  LemniscateSpectrum.mass_pos C.pos s.smooth.cf s.nz

theorem root_iff (unit : ‖ζ‖ = 1) (hw : -(7/2) < w.re) : C.Root ζ w ↔ C.Mode ζ w := by
  constructor
  · rintro ⟨X,s,j⟩
    exact ⟨X,s.toState,j,s.nz⟩
  · rintro ⟨X,s,j,p⟩
    exact ⟨_,s.normalize unit hw p,by rw [Jet.jump_lin,j]; ring⟩

theorem Shot.unique (s : C.Shot ζ w X) (t : C.Shot ζ w Y)
    (unit : ‖ζ‖ = 1) (hw : -(7/2) < w.re) :
    ∀ x ∈ Icc (0:ℝ) P, X.f x = Y.f x ∧ X.y x = Y.y x ∧ X.h x = Y.h x ∧ X.j x = Y.j x := by
  have p := s.toState.lin t.toState 1 (-1)
  have z := p.trivial unit hw (by simp [Jet.lin,s.slope,t.slope])
  intro x hx
  obtain ⟨a,b,c,d,_⟩ := p.smooth.zero C.pos z x hx
  simp only [Jet.lin,one_mul,neg_mul] at a b c d
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp b,sub_eq_zero.mp c,sub_eq_zero.mp d⟩

theorem Shot.jump_unique (s : C.Shot ζ w X) (t : C.Shot ζ w Y)
    (unit : ‖ζ‖ = 1) (hw : -(7/2) < w.re) : X.jump P ζ = Y.jump P ζ := by
  have e := s.unique t unit hw
  rw [Jet.jump,Jet.jump,(e 0 (left_mem_Icc.mpr C.pos.le)).2.2.1,
    (e P (right_mem_Icc.mpr C.pos.le)).2.2.1]

end Cell

end

section

namespace Cell
variable {P : ℝ} {C : Cell P} {ζ w μ d : ℂ} {X Y : Jet}

/-- The second vector has zero derivative at the crest, with inhomogeneity
along the first vector. No requirement is made on its second derivative jump. -/
structure Column (C : Cell P) (ζ μ d : ℂ) (X Y : Jet) : Prop where
  smooth : Y.Smooth
  seam : Y.Matches P ζ
  slope : Y.y 0 = 0
  source : ∀ x ∈ Icc (0:ℝ) P, C.op Y x = μ * Y.f x + d * X.f x

def coeff (P : ℝ) (X Y : Jet) : ℂ := pair P Y.f X.f / ↑(mass P Y.f)

def residual (P : ℝ) (X Y : Jet) : Jet := X.lin Y 1 (-(coeff P X Y))

namespace Column

theorem nontrivial (t : Column C ζ μ d X Y) (s : C.Shot ζ w X) (hd : d ≠ 0) :
    Y.Nonzero P := by
  by_contra h
  obtain ⟨x,hx,k⟩ := s.nz
  obtain ⟨a,b,c,_,e⟩ := t.smooth.zero C.pos h x hx
  have h₁ := t.source x hx
  simp only [op,a,b,c,e,mul_zero,sub_zero,zero_add] at h₁
  exact mul_ne_zero hd k h₁.symm

theorem projections (t : Column C ζ μ d X Y) (s : C.Shot ζ w X) (hd : d ≠ 0) :
    pair P Y.f X.f = coeff P X Y * ↑(mass P Y.f) ∧
    pair P (residual P X Y).f Y.f = 0 := by
  have h := mass_pos C.pos t.smooth.cf (t.nontrivial s hd)
  have e : pair P Y.f X.f = coeff P X Y * ↑(mass P Y.f) := by
    rw [coeff,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]
  refine ⟨e,?_⟩
  rw [pair_conj]
  change conj (pair P Y.f (fun x => 1 * X.f x + (-coeff P X Y)*Y.f x)) = 0
  rw [pair_right P t.smooth.cf s.smooth.cf t.smooth.cf,e,pair_self]
  ring_nf
  simp

theorem first (t : Column C ζ μ d X Y) (s : C.Shot ζ w X) (hd : d ≠ 0) (unit : ‖ζ‖ = 1) :
    (μ + d * coeff P X Y).re ≤ -(7/2) := by
  have h := mass_pos C.pos t.smooth.cf (t.nontrivial s hd)
  have e : pair P Y.f (C.op Y) = (μ + d * coeff P X Y) * ↑(mass P Y.f) := by
    rw [pair_congr C.pos (show EqOn (C.op Y) (fun x => μ * Y.f x + d * X.f x) (Icc 0 P)
        from fun _ hx => t.source _ hx),pair_right P t.smooth.cf t.smooth.cf s.smooth.cf,
      (t.projections s hd).1,pair_self]
    ring
  have k := C.pinned unit t.seam t.smooth t.slope
  rw [e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at k
  exact le_of_mul_le_mul_right k h

theorem second (t : Column C ζ μ d X Y) (s : C.Shot ζ w X) (hd : d ≠ 0) (unit : ‖ζ‖ = 1)
    (close : X.jump P ζ = 0) :
    ((w - d * coeff P X Y).re - 3) * mass P (residual P X Y).f ≤
      4 * (-(coeff P X Y) * Y.jump P ζ).re := by
  let a := coeff P X Y
  let V := residual P X Y
  have cv : V.Smooth := s.smooth.lin t.smooth _ _
  have mv : V.Matches P ζ := s.seam.lin t.seam _ _
  have jv : V.jump P ζ = -a*Y.jump P ζ := by
    unfold V residual
    rw [Jet.jump_lin,close,one_mul,zero_add]
  have dy : V.y 0 = 1 := by simp [V,residual,Jet.lin,s.slope,t.slope]
  have dv : EqOn (C.op V) (fun x => (w-d*a)*V.f x + ((w-d*a)*a-a*μ)*Y.f x) (Icc 0 P) := by
    intro x hx
    dsimp only [V,residual]
    rw [C.op_lin,s.eqn x hx,t.source x hx]
    simp only [Jet.lin,a]
    ring
  have k := C.growth unit mv cv
  have ortho : pair P V.f Y.f = 0 := (t.projections s hd).2
  rw [dy,jv,map_one,one_mul,pair_congr C.pos dv,
    pair_right P cv.cf cv.cf t.smooth.cf,ortho,mul_zero,add_zero,pair_self,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at k
  change ((w-d*a).re - 3)*mass P V.f ≤ 4*(-a*Y.jump P ζ).re
  linarith

/-- A strict sign replaces estimates on the other frequencies. -/
theorem sign (t : Column C ζ μ d X Y) (s : C.Shot ζ w X) (hd : d ≠ 0) (unit : ‖ζ‖ = 1)
    (close : X.jump P ζ = 0) (gap : -(1/2) < w.re + μ.re) :
    0 < (-(coeff P X Y) * Y.jump P ζ).re := by
  have r := t.first s hd unit
  have k := t.second s hd unit close
  have h : 0 < (w - d*coeff P X Y).re - 3 := by
    rw [Complex.add_re] at r
    rw [Complex.sub_re]
    linarith
  have m : (residual P X Y).Smooth := s.smooth.lin t.smooth _ _
  have y : (residual P X Y).y 0 ≠ 0 := by simp [residual,Jet.lin,s.slope,t.slope]
  have d' := (mul_pos h (m.positive C.pos y)).trans_le k
  linarith

end Column
end Cell

end

section

namespace Jet
variable {P : ℝ} {ζ : ℂ} {X : Jet}

def flip (P : ℝ) (ζ : ℂ) (X : Jet) : Jet where
  f x := -ζ * conj (X.f (P-x))
  y x := ζ * conj (X.y (P-x))
  h x := -ζ * conj (X.h (P-x))
  j x := ζ * conj (X.j (P-x))
  l x := -ζ * conj (X.l (P-x))

theorem reflect_deriv {f : ℝ → ℂ} {b : ℂ} {x : ℝ}
    (d : HasDerivAt f b (P-x)) (a : ℂ) :
    HasDerivAt (fun t => a * conj (f (P-t))) (-a * conj b) x := by
  have k : HasDerivAt (fun t => conj (f t)) (conj b) (P-x) :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (P-x) d
  have e := k.scomp x ((hasDerivAt_id' x).const_sub P)
  apply (e.const_mul a).congr_deriv
  simp

theorem Smooth.flip (s : X.Smooth) (P : ℝ) (ζ : ℂ) : (Jet.flip P ζ X).Smooth := by
  constructor
  · intro x
    simpa only [neg_neg,Jet.flip] using reflect_deriv (s.df (P-x)) (-ζ)
  · exact fun x => reflect_deriv (s.dy (P-x)) ζ
  · intro x
    simpa only [neg_neg,Jet.flip] using reflect_deriv (s.dh (P-x)) (-ζ)
  · exact fun x => reflect_deriv (s.dj (P-x)) ζ
  · exact continuous_const.mul (s.cl.comp (continuous_const.sub continuous_id)).star

theorem unit_prod (unit : ‖ζ‖ = 1) : conj ζ * ζ = 1 ∧ ζ * conj ζ = 1 := by
  have e : conj ζ * ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,unit]
    norm_num
  exact ⟨e,(mul_comm _ _).trans e⟩

theorem Matches.flip (s : X.Matches P ζ) (unit : ‖ζ‖ = 1) :
    (Jet.flip P ζ X).Matches P ζ := by
  have a (k : ℂ) : ζ * conj (ζ*k) = conj k := by
    rw [map_mul,←mul_assoc,(unit_prod unit).2,one_mul]
  constructor
  · simp only [Jet.flip,sub_self,sub_zero,s.m0,neg_mul,a,mul_neg]
  · simp only [Jet.flip,sub_self,sub_zero,s.m1,a]
  · simp only [Jet.flip,sub_self,sub_zero,s.m3,a]

theorem jump_flip (unit : ‖ζ‖ = 1) (X : Jet) :
    (Jet.flip P ζ X).jump P ζ = conj (X.jump P ζ) := by
  simp only [jump,flip,sub_self,sub_zero,map_sub,map_mul,starRingEnd_self_apply]
  rw [←mul_assoc,mul_neg,(unit_prod unit).1]
  ring
end Jet

namespace Cell
variable {P : ℝ} {C : Cell P} {ζ w : ℂ} {X : Jet}

theorem flip_op (C : Cell P) (ζ : ℂ) (X : Jet) (x : ℝ) :
    C.op (Jet.flip P ζ X) x = -ζ * conj (C.op X (P-x)) := by
  simp only [op,Jet.flip,C.even,C.odd,map_mul,map_add,map_sub,map_neg,map_div₀,map_pow,
    map_ofNat,Complex.conj_ofReal,Complex.ofReal_neg]
  ring

theorem Shot.flip (s : C.Shot ζ w X) (unit : ‖ζ‖ = 1) :
    C.Shot ζ (conj w) (Jet.flip P ζ X) := by
  refine ⟨⟨s.smooth.flip P ζ,s.seam.flip unit,?_⟩,?_⟩
  · intro x hx
    have e : P-x ∈ Icc (0:ℝ) P := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
    rw [C.flip_op,s.eqn _ e,map_mul]
    simp only [Jet.flip]
    ring
  · simp only [Jet.flip,sub_zero,s.seam.m1,s.slope,mul_one,(Jet.unit_prod unit).2]

theorem Shot.real_jump {a : ℝ} (s : C.Shot ζ a X) (unit : ‖ζ‖ = 1)
    (ha : -(7/2) < a) : ↑(X.jump P ζ).re = X.jump P ζ := by
  have b := s.flip unit
  rw [Complex.conj_ofReal] at b
  have e := b.jump_unique s unit ha
  rw [Jet.jump_flip unit] at e
  have h := congrArg Complex.im e
  simp only [Complex.conj_im] at h
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
end Cell

end

section

namespace Cell

variable {P : ℝ} {C : Cell P} {ζ w μ : ℂ} {X Y : Jet}

theorem Shot.difference (s : C.Shot ζ w X) (t : C.Shot ζ μ Y) :
    C.Column ζ μ (w-μ) X (X.lin Y 1 (-1)) := by
  refine ⟨s.smooth.lin t.smooth _ _,s.seam.lin t.seam _ _,
    by simp [Jet.lin,s.slope,t.slope],?_⟩
  intro x hx
  rw [C.op_lin,s.eqn x hx,t.eqn x hx]
  simp only [Jet.lin]
  ring

theorem Shot.compare (s : C.Shot ζ w X) (t : C.Shot ζ μ Y) (unit : ‖ζ‖ = 1)
    (close : X.jump P ζ = 0) (gap : -(1/2) < w.re + μ.re) (hne : w ≠ μ) :
    ∃ a : ℂ, (μ + (w-μ)*a).re ≤ -(7/2) ∧ 0 < (a * Y.jump P ζ).re := by
  have d := s.difference t
  have nz := sub_ne_zero.mpr hne
  have p := d.sign s nz unit close gap
  rw [Jet.jump_lin,close,one_mul,zero_add,neg_one_mul,neg_mul_neg] at p
  exact ⟨_,d.first s nz unit,p⟩

theorem Root.real (r : C.Root ζ w) (unit : ‖ζ‖ = 1) (near : -(1/4) < w.re) :
    ↑w.re = w := by
  obtain ⟨X,s,j⟩ := r
  have same : w = conj w := by
    by_contra h
    obtain ⟨a,_,d⟩ := s.compare (s.flip unit) unit j (by rw [Complex.conj_re];linarith) h
    rw [Jet.jump_flip unit,j,map_zero,mul_zero,Complex.zero_re] at d
    exact lt_irrefl _ d
  have p := congrArg Complex.im same
  rw [Complex.conj_im] at p
  exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)

theorem Shot.left {x y : ℝ} (s : C.Shot ζ x X) (t : C.Shot ζ y Y)
    (unit : ‖ζ‖ = 1) (j : X.jump P ζ = 0) (right : -(7/2) < y)
    (gap : -(1/2) < x+y) (lt : y < x) : (Y.jump P ζ).re < 0 := by
  obtain ⟨a,h,k⟩ := s.compare t unit j gap (by exact_mod_cast lt.ne')
  rw [Complex.add_re, Complex.mul_re, Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_re, Complex.ofReal_im,Complex.ofReal_im] at h
  have neg : a.re < 0 := by
    by_contra! m
    nlinarith [mul_nonneg (sub_nonneg.mpr lt.le) m]
  have u := t.real_jump unit right
  conv at k => rhs;rw [←u,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  by_contra! pos
  linarith [mul_nonpos_of_nonpos_of_nonneg neg.le pos]

theorem Shot.right {x y : ℝ} (s : C.Shot ζ x X) (t : C.Shot ζ y Y)
    (unit : ‖ζ‖ = 1) (j : X.jump P ζ = 0) (right : -(7/2) < y)
    (gap : -(1/2) < x+y) (lt : x < y) : 0 < (Y.jump P ζ).re := by
  obtain ⟨a,h,k⟩ := s.compare t unit j gap (by exact_mod_cast lt.ne)
  rw [Complex.add_re, Complex.mul_re, Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_re, Complex.ofReal_im,Complex.ofReal_im] at h
  have pos : 0 < a.re := by
    by_contra! m
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lt.le) m]
  have u := t.real_jump unit right
  conv at k => rhs;rw [←u,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  by_contra! neg
  linarith [mul_nonpos_of_nonneg_of_nonpos pos.le neg]

theorem Shot.simple (s : C.Shot ζ w X) (unit : ‖ζ‖ = 1) (j : X.jump P ζ = 0)
    (near : -(1/4) < w.re) (sy : Y.Smooth) (my : Y.Matches P ζ)
    (jy : Y.jump P ζ = 0) :
    ¬ (∀ x ∈ Icc (0:ℝ) P, C.op Y x = w*Y.f x + X.f x) := by
  intro h
  have c : C.Column ζ w 1 X (Y.lin X 1 (-(Y.y 0))) := by
    refine ⟨sy.lin s.smooth _ _,my.lin s.seam _ _,by simp [Jet.lin,s.slope],?_⟩
    intro x hx
    rw [C.op_lin,s.eqn x hx,h x hx]
    simp only [Jet.lin]
    ring
  have p := c.sign s one_ne_zero unit j (by linarith)
  rw [Jet.jump_lin,jy,j,mul_zero,mul_zero,zero_add,mul_zero,Complex.zero_re] at p
  exact lt_irrefl _ p

end Cell

end

end LemniscateSpectrum
