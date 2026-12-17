import Migration.Rolling.Estimates

namespace Migration.Rolling
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

/-- The factor for an endpoint upper bound has unit frequency spacing.
Changing the digit width from 704 to 352 therefore leaves the packed
odd series unchanged. -/
structure FactorInput where
  last : ℕ
  raw : ℕ
  c : ℕ
  shift : ℕ
  n : ℕ

namespace FactorInput

variable (g : FactorInput) (e : End) (j : ℕ)

def factor : Factor :=
  let a := rawWave 352 63 g.raw
  ⟨line 1 g.last a.re a.im,g.c,g.shift,g.n,351⟩

def sized := 2*e.top+1 ≤ g.n ∧ g.last ≤ g.n ∧ g.last ≤ 16383
instance : Decidable (g.sized e) := by unfold sized;infer_instance

def evaluate :=
  let left := shiftPair 352 g.n (Fast.val g.c)
  let p := e.ord j
  let mid := plusPair (shiftPair 352 (g.n+1) (p.forward 352 2 e.top))
    (p.backward 352 2 e.top (g.n-1))
  let a := packet 352 g.last 63 g.raw
  let right := Band.joint (a.forward 352 1 g.last) (a.backward 352 1 g.last g.n)
  plusPair (plusPair left mid) (minusPair (scalePair (2^g.shift) right))

def measure :=
  let x := g.evaluate e j
  (Lane.ok 351 x,g.c+(Compact.charge 351 x.1 + Compact.charge 351 x.2))

theorem coeff_room : Ready 352 16383 63 := by unfold Ready; decide +kernel

theorem evaluate_eq (h : Ready width e.top bias) (hj : j ≤ 4) (hg : g.sized e) :
    g.evaluate e j = Ceiling.info g.factor (jet e.table j) := by
  have he := h.good e.x (by decide : 1 ≤ 1) hj
  have hb : Ready 352 g.last 63 := coeff_room.mono hg.2.2
  have v : 2*e.top ≤ g.n-1 := Nat.le_sub_one_of_lt hg.1
  have w : 1*g.last ≤ g.n := by rw [one_mul]; exact hg.2.1
  have hf : packet 352 g.last 63 g.raw = (rawWave 352 63 g.raw).pack 352 g.last := by
    simp only [packet,rawWave,Wave.pack,read_eq hb.2.1]
  have hr := hb.good g.raw (by decide : 1 ≤ 1) (by decide : 0 ≤ 4)
  rw [Wave.order] at hr
  have ef := Wave.Good.forward (s:=2) (w:=352) he
  have er := Wave.Good.backward (s:=2) (w:=352) he v
  have gf := Wave.Good.forward (s:=1) (w:=352) hr
  have gr := Wave.Good.backward (s:=1) (w:=352) hr w
  simp only [show 352*2=width from rfl] at ef er
  simp only [mul_one] at gf gr
  rw [End.table,Wave.jet_data]
  simp only [evaluate,Ceiling.info,End.ord,h.pack _ (by decide : 1 ≤ 1) hj,
    Wave.data,factor,hf,Compact.reverse_eq,
    show 351+1=352 from rfl,ef,er,gf,gr]

theorem measure_eq (h : Ready width e.top bias) (hj : j ≤ 4) (hg : g.sized e) :
    g.measure e j = Ceiling.inspect g.factor (jet e.table j) := by
  have ex : extent (jet e.table j)+1 ≤ g.factor.n := by
    rw [End.table,Wave.jet_data,Wave.data,line_extent]
    exact hg.1
  have ey : extent g.factor.g ≤ g.factor.n := by
    simpa only [factor,line_extent,one_mul] using hg.2.1
  simp only [Ceiling.inspect,measure,g.evaluate_eq e j h hj hg,ex,ey,
    decide_true,Bool.true_and]
  rfl
end FactorInput


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.FactorInput.evaluate_eq
#print axioms Migration.Rolling.Numeric.FactorInput.measure_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

variable {s : Slab} {t : Trace} {j : ℕ} {δ k : ℚ} {g f : FactorInput}

def Trace.capTest (t : Trace) (m : ℕ) (l r : End) (g f : FactorInput)
    (j : ℕ) (δ k : ℚ) : Bool :=
  let a := g.measure l j
  let b := f.measure r j
  let bound := max a.2 b.2 + t.tail m j
  decide (g.sized l) && decide (f.sized r) && a.1 && b.1 &&
    decide ((bound:ℚ)/unit + δ ≤ k)

theorem Trace.cap_pass (h : s.Shape) (u : (compute s).report = t)
    (hj : j = 1 ∨ j = 3)
    (pass : t.capTest s.m s.l s.r g f j δ k = true) :
    Ceiling.test s.piece.a g.factor f.factor j δ k = true := by
  simp only [capTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  have r := pass.1.1.1
  have z : j ≤ 4 := by omega
  simp only [Ceiling.test,Slab.piece,Bool.and_eq_true,decide_eq_true_eq]
  rw [← tail_eq h u hj]
  simp only [Slab.angleData]
  rw [← g.measure_eq _ _ (h.ready.mono h.1) z r.1,
      ← f.measure_eq _ _ (h.ready.mono h.2.1) z r.2]
  exact ⟨⟨pass.1.1.2,pass.1.2⟩,pass.2⟩

def smallError (e : Errors) :=
  e.j.cap ≤ scaleA^2 ∧ e.d.cap ≤ scaleA^2 ∧ e.h.cap ≤ 2*scaleA^2
instance (e : Errors) : Decidable (smallError e) := by unfold smallError;infer_instance

theorem smallError.relative {e : Errors} (h : smallError e) : Relative e 160 := by
  have v := scale_pos
  constructor
  · apply le_trans _ (show (1:ℝ) ≤ 160^2 by norm_num)
    rw [Errors.square,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h.1
  · apply le_trans _ (show (1:ℝ) ≤ 160^3 by norm_num)
    rw [Errors.slope,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h.2.1
  · apply le_trans _ (show (1:ℝ) ≤ 160^4 by norm_num)
    rw [Errors.stress,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h.2.2


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.Trace.cap_pass
#print axioms Migration.Rolling.Numeric.smallError.relative

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

structure Barriers where
  l : FactorInput
  r : FactorInput
  a : FactorInput
  b : FactorInput

variable {s : Slab} {t : Trace} {g : Barriers} {δ k ε : ℚ} {e : Errors} {c : ℝ}

def Barriers.test (g : Barriers) (t : Trace) (m : ℕ) (l r : End) (δ k : ℚ) : Bool :=
  t.capTest m l r g.l g.r 1 δ k && t.capTest m l r g.a g.b 3 δ (27/40*k^3) &&
  decide (δ ≤ 1 ∧ k ≤ 160)

theorem Barriers.spec (h : s.Shape) (u : (compute s).report = t) (v : s.piece.Checks e)
    (b : smallError e) (pass : g.test t s.m s.l s.r δ k = true) (hc : |c| ≤ (δ:ℝ)) :
    s.piece.Shift c (δ:ℝ) ∧
    (∀ x ∈ Icc 0 1, ∀ y, |iteratedDeriv 1 (s.piece.F c x) y| ≤ (k:ℝ)) ∧
    ∀ x ∈ Icc 0 1, ∀ y, |iteratedDeriv 3 (s.piece.F c x) y| ≤ 27/40*(k:ℝ)^3 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
  have a := Trace.cap_pass h u (Or.inl rfl) pass.1.1
  have z := Trace.cap_pass h u (Or.inr rfl) pass.1.2
  have o := v.fits.angle.odd
  have d : (δ:ℝ) ≤ 1 := by exact_mod_cast pass.2.1
  have upper : (k:ℝ) ≤ 160 := by exact_mod_cast pass.2.2
  have hn : |(0:ℝ)| ≤ (δ:ℝ) := by rw [abs_zero]; exact (abs_nonneg _).trans hc
  have lo (x : ℝ) (hx : x ∈ Icc 0 1) (y : ℝ) : |s.piece.q 1 x y| ≤ 160 := by
    rw [← Piece.Shift.equal (u:=s.piece) (s:=x) (c:=0) rfl (by decide : 0 < 1)]
    exact (Ceiling.sound (by decide) a o hn hx y).trans upper
  have hi (x : ℝ) (hx : x ∈ Icc 0 1) (y : ℝ) : |s.piece.q 3 x y| ≤ 160^3 := by
    have p := Ceiling.sound (by decide) z o hn hx y
    rw [← Piece.Shift.equal (u:=s.piece) (s:=x) (c:=0) rfl (by decide : 0 < 3)]
    push_cast at p
    have nn := (abs_nonneg _).trans (Ceiling.sound (by decide) a o hn hx y)
    exact p.trans (by linarith only [pow_le_pow_left₀ nn upper 3])
  refine ⟨correct v b.relative hc d lo hi,fun _ hx y => Ceiling.sound (by decide) a o hc hx y,?_⟩
  intro x hx y
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Piece.F] using
    Ceiling.sound (by decide) z o hc hx y


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.Barriers.spec

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

variable {s : Slab} {t : Trace} {j : ℕ} {δ : ℚ}

structure Samples where
  q : ℕ → ℤ
  v : ℕ → ℤ
  w : ℕ → ℤ
  t : ℕ → ℤ

def cut (k : ℕ) (a : ℕ → ℤ) : Time.Coeff (k+1) := fun i => a i.val

def Trace.point (t : Trace) (k : ℕ) (l r : End) (j : ℕ) (a : ℕ → ℤ) :=
  decide ((detail l).atZero j = Time.value (cut k a) (-1)) &&
  decide ((detail r).atZero j = Time.value (cut k a) 1) &&
    Fast.all (fun i : Fin k => decide ((t.row i).atZero j = a (i.val+2)))

theorem Trace.point_eq (h : s.Shape) (u : (compute s).report = t) (hj : j ≤ 3)
    (a : ℕ → ℤ) : t.point (s.m-1) s.l s.r j a =
    Time.sample s.angleData j (cut s.angleData.tail.length a) := by
  rw [← s.size]
  simp only [point,Time.sample,Detail.atZero_eq (h.ready.mono h.1) hj,
    Detail.atZero_eq (h.ready.mono h.2.1) hj]
  have e (i : Fin s.angleData.tail.length) :
      (t.row i).atZero j = Time.zeroRow (jet (s.angleData.tail.get i) j) := by
    rw [Slab.get_tail,row_eq u i (by rw [← s.size];exact i.isLt)]
    have k : Ready width (s.tail i).top bias := h.ready
    rw [Detail.atZero_eq k hj]
  simp only [e]
  rfl

namespace Samples

def atPiece (a : Samples) {n m : ℕ} (p : Piece n m) : Time.Sample p :=
  ⟨cut _ a.q,cut _ a.v,cut _ a.w,cut _ a.t⟩

def test (a : Samples) (t : Trace) (k : ℕ) (l r : End) (δ : ℚ) :=
  let q := cut k a.q
  let v := cut k a.v
  t.point k l r 0 a.q && t.point k l r 1 a.v && t.point k l r 2 a.w &&
  t.point k l r 3 a.t &&
  decide ((Time.spread q:ℚ) < |(q 0:ℚ)| ∨ (Time.spread v:ℚ)+unit*δ < |(v 0:ℚ)|) &&
  decide (Time.size q ≤ 3*(unit:ℤ))

theorem test_eq (a : Samples) (h : s.Shape) (u : (compute s).report = t) :
    a.test t (s.m-1) s.l s.r δ = (a.atPiece s.piece).test δ := by
  unfold test
  dsimp only
  rw [Trace.point_eq h u (by decide : 0 ≤ 3),Trace.point_eq h u (by decide : 1 ≤ 3),
    Trace.point_eq h u (by decide : 2 ≤ 3),Trace.point_eq h u (by decide : 3 ≤ 3),← s.size]
  rfl

end Samples


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.Trace.point_eq
#print axioms Migration.Rolling.Numeric.Samples.test_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

namespace Samples

open Time Time.Block

variable {s : Slab} {t : Trace} {δ : ℚ}

def rotate (a : Samples) (k : ℕ) (x : Time.Frame) :=
  let q := cut k a.q
  let l := (Time.diff x.u).plus ((Time.Block.speed q unit).times (block x.v))
  let r := (Time.diff x.v).minus ((Time.Block.speed q unit).times (block x.u))
  Spin.anchor (point q unit 1) (point x.u Time.base 1) (point x.v Time.base 1) &&
    l.fits && r.fits && decide (l.cost+r.cost ≤ 1/10^10)

def cap (a : Samples) (k : ℕ) {m : ℕ} (b : Coeff m) :=
  upper (cut k a.t) unit + (upper (cut k a.v) unit)^3/2 + upper b scaleA +
    upper (cut k a.v) unit * upper (cut k a.w) unit

def vertical (a : Samples) (k : ℕ) {m : ℕ} (e : Coeff m) (x : Time.Frame) :=
  let b := series (cut k a.v) unit
  let g := (series (cut k a.t) unit).plus (((b.times b).times b).factor 1 2)
  let f := (series e scaleA).minus (b.times (series (cut k a.w) unit))
  ((g.factor (-1) 1).times (block x.v)).minus (f.times (block x.u))

def height (a : Samples) (k : ℕ) {n m : ℕ} (p : Piece n m)
    (e : Coeff m) (x : Time.Frame) (δ : ℚ) :=
  let f := (Time.diff x.z).plus (interval p ((block x.r).times (a.vertical k e x)))
  let d := duration p
  f.fits && decide (f.cost+d*15*a.cap k e*(1/10^9)+d*15*2^28*δ ≤ 6/10^7)

def coordinated (a : Samples) (k : ℕ) {n m : ℕ} (p : Piece n m)
    (e : Coeff m) (x : Time.Frame) (δ : ℚ) :=
  a.rotate k x && inside x.r && (x.sizeError p).test (5/10^11) &&
    a.height k p e x δ

theorem coordinated_eq (a : Samples) (x : Time.Frame)
    (h : s.Shape) (u : (compute s).report = t) :
    a.coordinated (s.m-1) s.piece t.even x δ = x.test (a.atPiece s.piece) δ := by
  rw [Trace.even_eq h u,← s.size]
  rfl

end Samples


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.Samples.coordinated_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

structure Side where
  bounds : Barriers
  sample : Samples
  frame : Time.Frame

def Trace.energy (t : Trace) (s : Slab) (e : Errors) (δ k : ℚ) :=
  let a := (t.budget s.m s.l s.r : ℚ)/unit + δ
  decide (7*max 0 (2*a^2 - Budget.lower s.piece + Budget.tol e δ k) ≤ 50*k^3)

variable {s : Slab} {t : Trace} {a : Side} {e : Errors} {δ k ε : ℚ} {c : ℝ}

theorem Trace.energy_eq (h : s.Shape) (u : (compute s).report = t) :
    t.energy s e δ k = Budget.energy s.piece e δ k := by
  have o : Mass.accepts s.piece.a 2 = true := ordered s
  rw [energy,budget_eq h u,Budget.energy,o,Bool.true_and]
  rfl

def Side.test (a : Side) (s : Slab) (t : Trace) (e : Errors) (δ k ε : ℚ) :=
  decide (smallError e) &&
  a.bounds.test t s.m s.l s.r δ k &&
  Budget.basic s.piece e δ k ε &&
  t.energy s e δ k &&
  a.sample.test t (s.m-1) s.l s.r δ &&
  a.sample.coordinated (s.m-1) s.piece t.even a.frame δ

theorem Side.complete (h : s.Shape) (u : (compute s).report = t)
    (ok : s.piece.Checks e) (pass : a.test s t e δ k ε = true)
    (hc : |c| ≤ (δ:ℝ)) (hp : 0 < s.piece.S) :
    ∃ r : s.piece.Regular c, Check (Piece.path r) (k:ℝ) (ε:ℝ)
      (s.piece.adjust (Time.read a.frame.r)) (s.piece.adjust (Time.read a.frame.z))
      (s.piece.record e (δ:ℝ)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Trace.energy_eq h u,
    Samples.test_eq _ h u,Samples.coordinated_eq _ _ h u] at pass
  obtain ⟨⟨⟨⟨⟨small,bounds⟩,basic⟩,energy⟩,sample⟩,frame⟩ := pass
  obtain ⟨sh,v,w⟩ := Barriers.spec h u ok small bounds hc
  obtain ⟨kp,z,y⟩ := Budget.basic_spec s.piece e δ k basic
  have b : s.piece.Control e c (δ:ℝ) (k:ℝ) (ε:ℝ) :=
    ⟨ok,sh,kp,v,w,fun _ hs => Budget.mass _ e δ k energy hc hs,z,y⟩
  have st := (a.sample.atPiece s.piece).good sample
  have r := st.regular hp ok.fits.angle.odd b.shift
  exact ⟨r,b.check (Time.Frame.scalar st frame) r⟩

def Description.base (d : Description) := d.withData (fun _ => 0) (fun _ => 0) (fun _ => 0)

theorem Description.transfer (d : Description) (q f p : ℕ → ℕ) :
    a.test d.base t d.errors δ k ε =
    a.test (d.withData q f p) t d.errors δ k ε := by
  have mm (v w l : ℕ → ℕ) : (d.withData v w l).mean =
      (fun i : Fin (d.m + d.m + 1) => extract 544 543 d.u i) := rfl
  simp only [Side.test, Budget.basic,Budget.z,Time.duration,Trace.energy,Budget.lower,
    Samples.coordinated,Time.Frame.sizeError,Time.Block.interval,Time.Block.mean,Samples.height,
    Description.base,Slab.piece,mm]
  rfl


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.Trace.energy_eq
#print axioms Migration.Rolling.Numeric.Side.complete
#print axioms Migration.Rolling.Numeric.Description.transfer

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

open AngleRecovery.Parametric.AngularPiece.Discount
open Assembly

abbrev Levels := ℤ × ℤ

def boundary (e : End) (x : Levels) : Boundary := ⟨e.table,x.1,x.2⟩

def values (f : Time.Frame) (v : ℤ) : Levels :=
  (Time.value f.r v,Time.value f.z v)

variable {a : Side} {s : Slab} {e : Errors} {i : ℕ} {t : Trace} {x y : Levels}

theorem radius_eq (g : End) {f : Time.Frame} {v : ℤ} (h : x = values f v) :
    (boundary g x).radius = (Time.point f.r Time.base v : ℝ) := by
  rw [h]
  simp only [boundary,values,Boundary.radius,Time.point,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_intCast]

theorem height_eq (g : End) {f : Time.Frame} {v : ℤ} (h : x = values f v) :
    (boundary g x).height = (Time.point f.z Time.base v : ℝ) := by
  rw [h]
  simp only [boundary,values,Boundary.height,Time.point,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_intCast]

theorem assemble (h : s.Shape) (u : (compute s).report = t)
    (ok : s.piece.Checks e) (hi : i ≤ 453) (hd : s.piece.d = (Grid.slot i).1)
    (hx : x = values a.frame 1) (hy : y = values a.frame (-1))
    (hb : a.test s t e (Assembly.error i) (Assembly.cap i) (quota i) = true) :
    Edge i (boundary s.r x) (boundary s.l y) := by
  have dur : s.piece.S = Grid.width i := by rw [Piece.S,Grid.width,hd]
  have pos : 0 < s.piece.S := dur.symm ▸ Grid.width_pos hi
  intro v hv
  obtain ⟨r,ck⟩ := Side.complete h u ok hb (Assembly.close hv i) pos
  rw [cap_eq,quota_eq] at ck
  refine ⟨⟨Piece.path r,s.piece.adjust (Time.read a.frame.r),s.piece.adjust (Time.read a.frame.z),
    s.piece.record e (Assembly.error i:ℝ)⟩,dur,ck,?_,?_,?_,?_,?_,?_⟩
  · change (Piece.path r).f 0 = _
    rw [Piece.right]
    funext z
    simp only [Boundary.angle,boundary,Slab.piece,Slab.angleData,zero_mul,sub_zero]
  · change (Piece.path r).f (Piece.path r).S = _
    rw [Piece.left]
    rfl
  · change s.piece.adjust (Time.read a.frame.r) 0 = _
    rw [Piece.adjust,zero_div,Time.read,Time.zero_eval,radius_eq _ hx]
  · change s.piece.adjust (Time.read a.frame.z) 0 = _
    rw [Piece.adjust,zero_div,Time.read,Time.zero_eval,height_eq _ hx]
  · change s.piece.adjust (Time.read a.frame.r) s.piece.S = _
    rw [Piece.adjust,div_self pos.ne',Time.read,Time.one_eval,radius_eq _ hy]
  · change s.piece.adjust (Time.read a.frame.z) s.piece.S = _
    rw [Piece.adjust,div_self pos.ne',Time.read,Time.one_eval,height_eq _ hy]

def Description.locals (d : Description) (t : Trace) (a : Side) (i : ℕ) (x y : Levels) : Prop :=
  d.base.Shape ∧ i ≤ 453 ∧ d.d = (Grid.slot i).1 ∧
  x = values a.frame 1 ∧ y = values a.frame (-1) ∧
  a.test d.base t d.errors (Assembly.error i) (Assembly.cap i) (quota i) = true

instance (d : Description) : Decidable (d.locals t a i x y) := by
  unfold Description.locals
  infer_instance

theorem Description.edge {d : Description} (ok : d.Valid t) (h : d.locals t a i x y) :
    Edge i (boundary d.r x) (boundary d.l y) := by
  obtain ⟨q,f,p,good⟩ := ok
  obtain ⟨shape,n,hd,hx,hy,hb⟩ := h
  have hs : (d.withData q f p).Shape := shape
  rw [d.transfer q f p] at hb
  exact assemble hs good.1 (checks hs good) n hd hx hy hb


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.assemble
#print axioms Migration.Rolling.Numeric.Description.edge
