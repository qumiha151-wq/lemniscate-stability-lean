import LengthGrowth.ActualFlow.ReadPrincipal

/-! A measurable formula for the full nonlinear source. The geometry
is evaluated using jointly continuous data up to order one. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 550000
open Quarter Matching
open Edge Corrector

open scoped ContDiff
variable {a : Profile} {L b m : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}


def readSource (a : Profile) (l z : ℝ) (f : ℝ → ℝ) (x q : ℝ) :=
  let s := stretch l z * x
  let d := driftEnd a l z f
  linearized a.k (truncated a (l+z) - a.k) s + readGap a l z f x q +
    bNonlin a.k (excess a l z f) s + d * rate (l+z) 1 (4*s) * (a.k s - 1) +
    endRate l z a.w d x * deriv f x

theorem readSource_eq (a : Profile) {l z : ℝ} (h : 1 ≤ l) (hz : |z| ≤ 1/2)
    (v : ℝ → ℝ) (x : ℝ) :
    scaleSource a l z v x = readSource a l z v x (iteratedDeriv 4 v x) := by
  simp only [readSource,scaleSource,readGap_eq a h hz]

theorem readExcess (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hc : Continuous b) (hb : ∀ t, |b t| ≤ 1/2) (h : ReadOne u) :
    ReadOne (fun t => excess a (L t) (b t) (u t)) := by
  have hd : Continuous (fun t => stretch (L t) (b t)) :=
    continuous_const.add (hc.div hl (fun t => by linarith [hL t]))
  have hj' (t : ℝ) : 1 ≤ L t + b t := by linarith [hL t,(abs_le.mp (hb t)).1]
  have hT := ReadOne.cut a (L := fun t => L t + b t) (hl.add hc) hj'
  have hU := h.dilate hd (fun t => stretch_pos (by linarith [hL t]) (hb t))
  exact (hT.sub (.profile a)).add hU

private theorem read_eval {f : ℝ → ℝ → ℝ} {j : ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hj : Continuous j) :
    Continuous (fun t => f t (j t)) :=
  hf.comp (continuous_id.prodMk hj)

theorem readDrift (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hc : Continuous b) (hb : ∀ t, |b t| ≤ 1/2) (h : ReadOne u) :
    Continuous (fun t => driftEnd a (L t) (b t) (u t)) := by
  have hE := readExcess a hl hL hc hb h
  unfold driftEnd restore
  exact read_eval (f := fun t => Quarter.G (a.k + excess a (L t) (b t) (u t)))
    (j := fun t => L t + b t) ((ReadOne.profile a).add hE).velocity (hl.add hc)

theorem readEnd (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hc : Continuous b) (hb : ∀ t, |b t| ≤ 1/2) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ => endRate (L p.1) (b p.1) a.w (g p.1) p.2) := by
  have hV : Continuous (fun p : ℝ × ℝ => g p.1) := hg.comp continuous_fst
  have hL' : Continuous (fun p : ℝ × ℝ => L p.1) := hl.comp continuous_fst
  have hb' : Continuous (fun p : ℝ × ℝ => b p.1) := hc.comp continuous_fst
  have h1 (p : ℝ × ℝ) : L p.1 ≠ 0 := by linarith [hL p.1]
  have h2 (p : ℝ × ℝ) : L p.1+b p.1 ≠ 0 := by linarith [hL p.1,(abs_le.mp (hb p.1)).1]
  exact (((hV.neg.sub continuous_const).sub (continuous_const.mul (hb'.div hL' h1))).mul
    continuous_snd).div (hL'.add hb') h2

theorem readSource_meas (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hc : Continuous b) (hb : ∀ t, |b t| ≤ 1/2) (h : ReadOne u)
    (hq : Measurable (Function.uncurry v)) :
    Measurable (fun p : ℝ × ℝ => readSource a (L p.1) (b p.1) (u p.1) p.2 (v p.1 p.2)) := by
  let d (t : ℝ) := stretch (L t) (b t)
  let j (t : ℝ) := L t + b t
  let g (t : ℝ) := driftEnd a (L t) (b t) (u t)
  have h1 (t : ℝ) : 1 ≤ L t := by linarith [hL t]
  have hd : Continuous d := continuous_const.add (hc.div hl (fun t => by linarith [hL t]))
  have hj : Continuous j := hl.add hc
  have hj' (t : ℝ) : 1 ≤ j t := by unfold j; linarith [hL t,(abs_le.mp (hb t)).1]
  have hE := readExcess a hl hL hc hb h
  have hG : Continuous g := readDrift a hl hL hc hb h
  have hS : Continuous (fun p : ℝ × ℝ => d p.1*p.2) := (hd.comp continuous_fst).mul continuous_snd
  have hP : Continuous (fun p : ℝ × ℝ => (p.1,d p.1*p.2)) := continuous_fst.prodMk hS
  have hQ : Continuous (fun p : ℝ × ℝ => (p.1,4*(d p.1*p.2))) := continuous_fst.prodMk ((continuous_const (y := (4:ℝ))).mul hS)
  have hV : Continuous (fun p : ℝ × ℝ => g p.1) := hG.comp continuous_fst
  have hF := readEnd a hl hL hc hb hG
  have hA := (read_cut_linear a hj hj').comp hP.measurable
  have hB := readGap_meas a hl h1 hc hb h hq
  have hC := (hE.remainder a).comp hP.measurable
  have hD := (hV.mul ((rate_cont hj hj' 1).comp hQ)).mul
    ((a.smooth.1.continuous.comp hS).sub (continuous_const (y := (1:ℝ))))
  simp only [readSource]
  refine Measurable.add (Measurable.add (Measurable.add (Measurable.add ?_ ?_) ?_) ?_) ?_
  · exact hA
  · exact hB
  · exact hC
  · exact hD.measurable
  · exact (hF.mul h.slope).measurable


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.readSource_eq
#print axioms LengthGrowth.RotatingFront.Rows.Join.readSource_meas
