import LengthGrowth.ActualFlow.ReadDomain

/-! Joint continuity of the first two entries of a prescribed path is
enough for continuity of the length velocity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector


variable {L b : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

theorem readTerm_cont (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (hc : Continuous b) (hb : ∀ t : ℝ, |b t| ≤ 1/2) :
    Continuous (Function.uncurry (fun t => endTermAt a (L t) (b t) (u t) (v t))) := by
  let m (t : ℝ) := stretch (L t) (b t)
  have cm : Continuous m :=
    continuous_const.add (hc.div hl (fun t => by linarith [hL t]))
  have mp : Continuous (fun q : ℝ × ℝ => m q.1) := cm.comp continuous_fst
  have cs : Continuous (fun q : ℝ × ℝ => (q.1,m q.1*q.2)) :=
    continuous_fst.prodMk (mp.mul continuous_snd)
  have hs : ∀ t : ℝ, 1 ≤ L t+b t := fun t => by linarith [hL t,(abs_le.mp (hb t)).1]
  have h₀ := truncated_jet_cont a (L := fun t => L t + b t) (hl.add hc) hs 0
  have h₁ := truncated_jet_cont a (L := fun t => L t + b t) (hl.add hc) hs 1
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at h₀ h₁
  have hk := (h₀.comp cs)
  have hp := (h₁.comp cs)
  have hm := mp
  exact ((((continuous_const.mul hp).mul hv).sub
    (((continuous_const.mul hm).mul (hk.pow 3)).mul hu)).add
      ((hv.pow 2).div hm (fun q => (stretch_pos (by linarith [hL q.1] : 1 ≤ L q.1) (hb q.1)).ne'))).sub
        (hm.mul (((((continuous_const.mul (hk.pow 2)).mul (hu.pow 2)).add
          ((continuous_const.mul hk).mul (hu.pow 3)))).add
          ((hu.pow 4).div_const 2)))


private theorem read_diagonal {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ}
    (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) (hk : Continuous k) :
    Continuous (fun t => f t (k t)) :=
  hf.comp (continuous_id.prodMk hk)

private theorem readCore_cont (a : Profile) {k : ℝ → ℝ} (hk : Continuous k)
    (hp : ∀ t, 1 ≤ k t) :
    Continuous (fun t => Quarter.G (truncated a (k t)) (k t)) :=
  read_diagonal (f := fun t x => Quarter.G (truncated a (k t)) x)
    (truncated_G_cont a hk hp) hk


theorem readRate_cont (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (hs : ∀ t, 0 ≤ t → EndSlice (L t) (u t) (v t))
    (hc : Continuous b) (hb : ∀ t : ℝ, |b t| ≤ 1/2) :
    ContinuousOn (fun t => lengthRate a (L t) (b t) (u t)) (Ici 0) := by
  have hp : ∀ t : ℝ, 1 ≤ L t+b t := fun t => by linarith [hL t,(abs_le.mp (hb t)).1]
  have hg := readCore_cont a (k := fun t => L t+b t) (hl.add hc) hp
  let f (t : ℝ) := endTermAt a (L t) (b t) (u t) (v t)
  have hf : Continuous (Function.uncurry f) := readTerm_cont a hl hL hu hv hc hb
  have hi := read_diagonal (f := fun t y => ∫ x in (0:ℝ)..y, f t x) (moving_integral hf) hl
  refine ((hg.add hi).neg.sub (continuous_const (y := a.w))).continuousOn.congr ?_
  intro t ht
  have ht' := hs t ht
  exact congrArg (fun q => -q - a.w)
    (driftEnd_integral a (hL t) (hb t) ht'.cont ht'.mem ht'.diff ht'.right)


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.readRate_cont
