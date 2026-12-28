import LengthGrowth.LongChords.ZeroTransport

/-! # Transport integrated in logarithmic scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

theorem total_rate {F G : ℝ → ℝ → ℝ} (i : 0<h)
    (p : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ))
    (q : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (v : ∀ s,0<s → ∀ x,HasDerivAt (fun t => F t x) (G s x/s) s) :
    HasDerivAt (fun t => total (F t)) (total (G h)/h) h := by
  have g : ContinuousOn (Function.uncurry (fun t x => G t x/t)) (Ioi 0 ×ˢ univ) :=
    q.div continuousOn_fst fun _ b => ne_of_gt b.1
  have z := prod_mono (Subset.refl (Ioi (0:ℝ))) (subset_univ unitSeg)
  unfold total
  rw [←intervalIntegral.integral_div]
  exact fixed zero_le_one (Ioi_mem_nhds i) (p.mono z) (g.mono z) fun s l x _ => v s l x

theorem ctilt (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g) (m h) :
    Continuous (tilt k d m f g h) :=
  ((cforce l e p q m h).mul (crate p _ _)).add ((cforce l e q p m h).mul (crate q _ _))

theorem dbook (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g)
    (u : 0<m) (i : 0<h) (j : Continuous L) :
    HasDerivAt (book k d m f g L) (due k d m f g L h/h) h := by
  have a := (static p.ct u).longer
  have b := (static q.ct u).longer
  have y := a.tip_ct b l e continuousOn_snd (static p.cd u).longer (static q.cd u).longer
  have v := total_rate (F:=edge k d m f g)
    (G:=fun r x => tip k d m f g r x-tilt k d m f g r x) i
    (a.edge_ct b l continuousOn_snd d) (y.sub (a.tilt_ct b l e continuousOn_snd))
    (fun _ z x => (edge_scale l e z p q m x).congr_deriv (by rw [face_eq];ring))
  have t := a.bill_ct b l e continuousOn_snd (static p.cd u).longer (static q.cd u).longer
  have r := (a.both b l e continuousOn_snd).1
  have c := total_rate (F:=fun h x => correction k d m f g h x*L x)
    (G:=fun h x => bill k d m f g h x*L x) i
    (r.mul (j.comp continuous_snd).continuousOn) (t.mul (j.comp continuous_snd).continuousOn)
    (fun _ z x => ((dcorrection l e p q u z x).mul_const (L x)).congr_deriv (by ring))
  apply (c.sub (v.const_mul (total L))).congr_deriv
  rw [total_diff (ctip l e p q m h) (ctilt l e p.ct q.ct m h),due]
  change pair (bill k d m f g h) L/h-total L*(_/h)=_
  ring

theorem book_cap (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g)
    (u : 0<m) (i : 0<h) (j : Continuous L) :
    |book k d m f g L h|≤4/k*total (fun x => |L x|) := by
  have b := pair_abs (cboth l e p q u i).1 j (fun x _ => correction_cap l i p q d m x)
  have a : |total (edge k d m f g h)|≤1/k := by
    apply (total_abs _).trans
    refine (total_mon (cedge l p q d m h).abs (g:=fun _ => 1/k) continuous_const ?_).trans_eq
      (total_const _)
    intro x
    unfold edge phi
    rw [abs_of_nonneg (val_bounds l _).1]
    exact (val_bounds l _).2
  unfold book
  apply (abs_sub _ _).trans
  rw [abs_mul,show 4/k=3/k+1/k by ring,add_mul]
  apply add_le_add b
  rw [mul_comm (1/k)]
  exact mul_le_mul (total_abs _) a (abs_nonneg _) ((abs_nonneg _).trans (total_abs _))
end Cap

end

/-! ## Exact integrated identity on any fixed scale interval -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {E : Type*} [TopologicalSpace E] {D : Set E}
  {n j x₁ y₁ : E → ℝ} {F G : E → ℝ → ℝ}

theorem ctotal (p : ContinuousOn (Function.uncurry F) (D ×ˢ univ)) :
    ContinuousOn (fun z => total (F z)) D := param p continuousOn_const 0

theorem cpair (p : ContinuousOn (Function.uncurry F) (D ×ˢ univ))
    (q : ContinuousOn (Function.uncurry G) (D ×ˢ univ)) :
    ContinuousOn (fun z => pair (F z) (G z)) D :=
  ctotal (F:=fun z x => F z x*G z x) (p.mul q)

theorem Track.accounts {H : E → ℝ → ℝ} (a₁ : Track D n j F) (b₁ : Track D n j G)
    (l : 0<k) (e : 0<d) (y : ContinuousOn (Function.uncurry H) (D ×ˢ univ)) :
    ContinuousOn (fun z => book k d (n z) (F z) (G z) (H z) (j z)) D ∧
    ContinuousOn (fun z => pair (weight k d (n z) (F z) (G z) (j z)) (H z)) D := by
  obtain ⟨u,v⟩ := a₁.longer.both b₁.longer l e continuousOn_snd
  have r := a₁.longer.edge_ct b₁.longer l continuousOn_snd d
  exact ⟨(cpair (F:=fun z => correction k d (n z) (F z) (G z) (j z)) u y).sub
    ((ctotal y).mul (ctotal (F:=fun z => edge k d (n z) (F z) (G z) (j z)) r)),
    cpair (F:=fun z => weight k d (n z) (F z) (G z) (j z)) v y⟩

theorem cdue (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (u : 0<m) (j : Continuous L) :
    ContinuousOn (due k d m f g L) (Ioi 0) := by
  have a := (static p.ct u).longer
  have b := (static q.ct u).longer
  have v := (static p.cd u).longer
  have z := (static q.cd u).longer
  have r := cpair (F:=bill k d m f g) (G:=fun _ => L)
    (a.bill_ct b l e continuousOn_snd v z) (j.comp continuous_snd).continuousOn
  have t := ctotal (F:=tip k d m f g) (a.tip_ct b l e continuousOn_snd v z)
  have h := ctotal (F:=tilt k d m f g) (a.tilt_ct b l e continuousOn_snd)
  exact r.sub (continuousOn_const.mul (t.sub h))

def logInt (a b : ℝ) (f : ℝ → ℝ) := ∫ h in a..b,f h/h

theorem log_primitive (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (u : 0<m)
    (j : Continuous L) (i : 0<a) (r : a≤b) :
    logInt a b (due k d m f g L)=book k d m f g L b-book k d m f g L a := by
  have t : Icc a b ⊆ Ioi 0 := fun _ x => i.trans_le x.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le r]
    exact fun _ x => dbook l e p q u (t x) j
  exact ContinuousOn.intervalIntegrable_of_Icc r (((cdue l e p q u j).mono t).div
    continuousOn_id (fun _ x => ne_of_gt (t x)))
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.dbook
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.book_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.log_primitive
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Track.accounts
