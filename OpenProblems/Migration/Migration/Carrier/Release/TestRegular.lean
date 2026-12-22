import Migration.Carrier.Release.FrozenCancellation

/-! # Smooth polynomial tests along every field interpolation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Modulation Wiener.Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}
  {z a b c v : E → ℂ} {x t : E → ℝ} {p : E → Fields}

theorem square_at (h : ContDiffAt ℝ ∞ z y) :
    ContDiffAt ℝ ∞ (fun i => square (z i)) y := by
  simp only [square,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact ((realC h).mul (realC h)).add ((imagC h).mul (imagC h))

theorem one_at (h : ContDiffAt ℝ ∞ z y) (d : ContDiffAt ℝ ∞ a y) :
    ContDiffAt ℝ ∞ (fun i => one (z i) (a i)) y :=
  (bar h).mul d

theorem two_at (h : ContDiffAt ℝ ∞ z y) (d : ContDiffAt ℝ ∞ a y)
    (f : ContDiffAt ℝ ∞ b y) : ContDiffAt ℝ ∞ (fun i => two (z i) (a i) (b i)) y :=
  ((castC (square_at h)).mul (one_at h f)).sub ((one_at h d).pow 2)

theorem three_at (h : ContDiffAt ℝ ∞ z y) (d : ContDiffAt ℝ ∞ a y)
    (f : ContDiffAt ℝ ∞ b y) (g : ContDiffAt ℝ ∞ c y) :
    ContDiffAt ℝ ∞ (fun i => three (z i) (a i) (b i) (c i)) y :=
  ((((castC (square_at h)).pow 2).mul (one_at h g)).sub
    (((contDiffAt_const.mul (castC (square_at h))).mul (one_at h d)).mul (one_at h f))).add
      (contDiffAt_const.mul ((one_at h d).pow 3))

theorem cubic_at (h : ContDiffAt ℝ ∞ x y) (g : ContDiffAt ℝ ∞ t y)
    (d : ContDiffAt ℝ ∞ a y) (f : ContDiffAt ℝ ∞ b y) (l : ContDiffAt ℝ ∞ c y) :
    ContDiffAt ℝ ∞ (fun i => cubic (x i) (t i) (a i) (b i) (c i)) y := by
  have u := k_smooth.contDiffAt.comp y h
  have m := (g.mul u).add (imagC d)
  exact (((((imagC l).sub ((contDiffAt_const.mul (realC d)).mul (imagC f))).sub
    ((realC f).mul m)).add ((contDiffAt_const.mul ((realC d).pow 2)).mul m)).add
      (((contDiffAt_const.mul g).mul u).mul ((imagC d).pow 2))).add
        (((imagC d).pow 3).div_const _)

theorem clear_at (h : ContDiffAt ℝ ∞ x y) (f : ContDiffAt ℝ ∞ p y) :
    ContDiffAt ℝ ∞ (fun i => Wiener.Polynomial.clear (x i) (p i)) y := by
  have g := castC (square_at f.fst)
  have w := f.fst.mul ((bar f.fst).pow 2)
  have d := one_at f.fst f.snd.fst
  exact (imagC ((bar (T_smooth.contDiffAt.comp y h)).mul
    (((g.pow 3).mul (w.mul f.snd.snd.snd.snd)).sub
      ((contDiffAt_const.mul (g.pow 2)).mul (bar d))))).add
    (cubic_at h (square_at f.fst) d (two_at f.fst f.snd.fst f.snd.snd.fst)
      (three_at f.fst f.snd.fst f.snd.snd.fst f.snd.snd.snd.fst))

theorem test_at (h : ContDiffAt ℝ ∞ x y) (d : ContDiffAt ℝ ∞ z y)
    (g : ContDiffAt ℝ ∞ t y) (f : ContDiffAt ℝ ∞ p y) (n : z y ≠ 0) (l : t y ≠ 0) :
    ContDiffAt ℝ ∞ (fun i => test (x i) (z i) (t i) (p i)) y := by
  have a := ((((d.norm ℝ n).pow 9).mul g).inv (mul_ne_zero
    (pow_ne_zero 9 (norm_ne_zero_iff.mpr n)) l))
  exact (a.mul (contDiffAt_const.sub (contDiffAt_const.mul
    (realC ((f.fst.sub d).mul (d.inv n)))))).mul (clear_at h f)

theorem test_fast (ζ : ℂ) (r : ℝ) (u : Fields) :
    Function.Periodic (fun x => test x ζ r u) (2*π) := by
  intro x
  simp only [test,Wiener.Polynomial.clear,transverse,Wiener.Polynomial.cubic,T_period x,k_period x]

end

/-! ## The modulated background in both spatial variables -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable (h : Control Y J δ) {q : Room}

def cellAt (q : Room) : CellPoint := (q.1.1,q.2.2,q.1.2.2.2,q.2.1)

def probe (Y : ℝ → ℝ → ℂ) (q : Room) (p : Fields) :=
  Wiener.Polynomial.evaluate Y (cellAt q) (expanded Y (cellAt q) + p)

theorem cell_at (q : Room) : ContDiffAt ℝ ∞ cellAt q := by
  have i : ContDiffAt ℝ ∞ (fun x : Room => x) q := contDiffAt_id
  exact i.fst.fst.prodMk (i.snd.snd.prodMk (i.fst.snd.snd.snd.prodMk i.snd.fst))

include d in
theorem expanded_at {u : CellPoint} (m : u.2.2.1 ∈ J) :
    ContDiffAt ℝ ∞ (expanded Y) u := by
  have a := d.sample_smooth (p:=u) m
  have f : ContDiffAt ℝ ∞ (fun x : CellPoint => x.1) u := contDiffAt_id.fst
  have g := castC f
  exact (a.value f).prodMk ((g.mul (a.slope f)).prodMk
    (((g.pow 2).mul a.b).prodMk (((g.pow 2).mul a.c).prodMk
      (g.mul (a.V.add (g.mul a.W))))))

include h w in
theorem probe_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E}
    {F : E → Room} {G : E → Fields} (u : ContDiffAt ℝ ∞ F i) (v : ContDiffAt ℝ ∞ G i)
    (m : (F i).1 ∈ block J δ) : ContDiffAt ℝ ∞ (fun z => probe Y (F z) (G z)) i := by
  have c := (cell_at _).comp i u
  have f : (cellAt (F i)).2.2.1 ∈ J := m.2.2.2
  have a := h.base.sample_smooth (p:=cellAt (F i)) f
  have n : (Modulation.sample Y (cellAt (F i))).z ≠ 0 := h.base.regular _ f _
  have k : ContDiffAt ℝ ∞ (fun x : CellPoint => x.1) (cellAt (F i)) := contDiffAt_id.fst
  have a₁ := (a.value k).comp i c
  have a₂ := (a.z.norm ℝ n).comp i c
  have a₃ := ((expanded_at h.base f).comp i c).add v
  exact test_at u.snd.snd a₁ a₂ a₃
    (h.full w (p:=cellAt (F i)) ⟨m.1,f⟩) (norm_ne_zero_iff.mpr n)

theorem probe_zero (Y : ℝ → ℝ → ℂ) (u v x : ℝ) (p : Fields) :
    probe Y ((0,r,z,u),v,x) p =
      Wiener.Polynomial.test x (da Y u v) ‖da Y u v‖ (frozen (da Y u v) + p) := by
  simp only [probe,cellAt,Wiener.Polynomial.evaluate,factor_zero,expanded,
    Scale.split_fields,zero_smul,add_zero]
  rfl

theorem probe_fast (Y : ℝ → ℝ → ℂ) (q : Room) (p : Fields) :
    probe Y (q+fastPeriod) p = probe Y q p := by
  rcases q with ⟨⟨e,r,z,u⟩,v,x⟩
  have b : Modulation.sample Y (e,x+2*π,u,v) = Modulation.sample Y (e,x,u,v) :=
    sample_fast Y e u v x
  simp only [probe,fastPeriod,Prod.mk_add_mk,add_zero,cellAt,Wiener.Polynomial.evaluate,
    Modulation.factor,expanded,b]
  exact test_fast _ _ _ _

include w in
theorem probe_slow (q : Room) (p : Fields) :
    probe Y (q+slowPeriod) p = probe Y q p := by
  rcases q with ⟨⟨e,r,z,u⟩,v,x⟩
  have b : Modulation.sample Y (e,x,u,v+2*π) = Modulation.sample Y (e,x,u,v) :=
    w.sample_slow e x u v
  simp only [probe,slowPeriod,Prod.mk_add_mk,add_zero,cellAt,Wiener.Polynomial.evaluate,
    Modulation.factor,expanded,b]

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.test_at
#print axioms MigrationGeometry.Carrier.Release.test_fast
#print axioms MigrationGeometry.Carrier.Release.probe_at
#print axioms MigrationGeometry.Carrier.Release.probe_zero
