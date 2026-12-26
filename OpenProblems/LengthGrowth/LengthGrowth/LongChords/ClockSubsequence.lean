import LengthGrowth.LongChords.CommonClock

/-! # A common subsequence for the clock and energy -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
namespace Flow
variable (p : Flow T K M)

theorem drop : AntitoneOn p.clockEnergy (Icc 0 1) := fun _ i _ j r =>
  p.ordered (p.within i).1 (p.within j).1 (p.mono.monotoneOn i j r)
theorem mass_bound (i : t∈Icc 0 1) : |p.clockEnergy t|≤M^2 :=
  (abs_of_nonneg (p.positive _)).le.trans (p.bounded (p.within i))
theorem sum (i : s∈Icc 0 1) (j : t∈Icc 0 1) :
    dist (p.phys s) (p.phys t)+dist (p.clockEnergy s) (p.clockEnergy t)=p.span*dist s t := by
  simp only [Real.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (p.mono.monotoneOn i j h)),
      abs_of_nonneg (sub_nonneg.mpr (p.drop i j h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [p.affine i,p.affine j]
  · rw [abs_of_nonneg (sub_nonneg.mpr (p.mono.monotoneOn j i h)),
      abs_of_nonpos (sub_nonpos.mpr (p.drop j i h)),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [p.affine i,p.affine j]

theorem lipschitz :
    LipschitzOnWith (T+M^2).toNNReal p.phys (Icc 0 1) ∧
    LipschitzOnWith (T+M^2).toNNReal p.clockEnergy (Icc 0 1) := by
  have k (s) (i : s∈Icc 0 1) (t) (j : t∈Icc 0 1) :=
    (p.sum i j).le.trans (mul_le_mul_of_nonneg_right
      (p.span_up.trans (Real.le_coe_toNNReal _)) dist_nonneg)
  exact ⟨LipschitzOnWith.of_dist_le_mul (fun s i t j =>
    (le_add_of_nonneg_right dist_nonneg).trans (k s i t j)),
    LipschitzOnWith.of_dist_le_mul (fun s i t j =>
    (le_add_of_nonneg_left dist_nonneg).trans (k s i t j))⟩

theorem inside (i : t∈Ioo 0 1) : p.phys t∈Ioo 0 T :=
  ⟨p.initial.symm.trans_lt (p.mono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self i) i.1),
    (p.mono (Ioo_subset_Icc_self i) (right_mem_Icc.mpr zero_le_one) i.2).trans_eq p.last⟩

theorem derivative (i : t∈Ioo 0 1) :
    HasDerivAt p.phys (p.span/(1+p.loss (p.phys t))) t := by
  have a := (p.inside i).1
  have b := p.span_pos
  have c := p.pos_loss (p.phys t)
  have e : HasDerivAt p.time ((1+p.loss (p.phys t))/p.span) (p.phys t) := by
    have x := (((hasDerivAt_id' (p.phys t)).add_const (p.energy 0)).sub
      (dE p.flow a K)).div_const p.span
    rw [sub_neg_eq_add] at x
    exact x
  have k := p.lipschitz.1.continuousOn.continuousAt (Icc_mem_nhds i.1 i.2)
  have v := HasDerivAt.of_local_left_inverse k e (by positivity) (by
    filter_upwards [Icc_mem_nhds i.1 i.2] with x j
    exact p.right j)
  rwa [inv_div] at v

end Flow
end Material
end Recovery

end

/-! ## Simultaneous compactness of the physical clock and scaled energy -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Phase.Transport
variable {k₁ : ℕ → ℝ} {τ m₁ U : ℝ → ℝ} {Δ : ℝ} {j : ℕ → ℕ}
variable {ps : ∀ n,Flow T (k₁ n) M}

theorem tight {F : ℕ → ℝ → ℝ} {L : NNReal}
    (h : ∀ n,LipschitzOnWith L (F n) (Icc 0 1)) : Compactness.Tight (Icc 0 1) F := by
  intro ε e
  have i : 0≤(L:ℝ) := L.coe_nonneg
  refine ⟨ε/(L+1),by positivity,Eventually.of_forall fun n s x t y l => ?_⟩
  apply ((h n).dist_le_mul _ x _ y).trans_lt
  have g := (lt_div_iff₀ (by positivity : 0<(L:ℝ)+1)).mp l
  linarith only [g,dist_nonneg (x:=s) (y:=t)]

structure Clocks (ps : ∀ n,Flow T (k₁ n) M) (τ m₁ : ℝ → ℝ) : Prop where
  physical : TendstoUniformlyOn (fun n => (ps n).phys) τ atTop (Icc 0 1)
  energy : TendstoUniformlyOn (fun n => (ps n).clockEnergy) m₁ atTop (Icc 0 1)

theorem extraction (ps : ∀ n,Flow T (k₁ n) M) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ τ m₁,Clocks (k₁:=k₁ ∘ j) (fun n => ps (j n)) τ m₁ := by
  obtain ⟨j,i,τ,_,v⟩ := Compactness.subsequence (F:=fun n => (ps n).phys)
    (C:=T) isCompact_Icc (fun n x s => (abs_of_nonneg ((ps n).within s).1).le.trans ((ps n).within s).2)
    (fun n => (ps n).lipschitz.1.continuousOn) (tight fun n => (ps n).lipschitz.1)
  obtain ⟨k,l,m,_,o⟩ := Compactness.subsequence (F:=fun n => (ps (j n)).clockEnergy)
    (C:=M^2) isCompact_Icc (fun n _ => (ps (j n)).mass_bound)
    (fun n => (ps (j n)).lipschitz.2.continuousOn) (tight fun n => (ps (j n)).lipschitz.2)
  exact ⟨j ∘ k,i.comp l,τ,m,⟨Sequence.reindex l.tendsto_atTop v,o⟩⟩

end Material
end Recovery

end

/-! ## Endpoints and the affine balance of the limiting clock -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Phase.Transport
variable {k₁ : ℕ → ℝ} {τ m₁ U : ℝ → ℝ} {Δ : ℝ} {j : ℕ → ℕ}
variable {ps : ∀ n,Flow T (k₁ n) M}

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl

theorem scale : Scale T τ := by
  have i : LipschitzOnWith (T+M^2).toNNReal τ (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x p y q =>
      le_of_tendsto_of_tendsto' ((cl.physical.tendsto_at p).dist (cl.physical.tendsto_at q))
        tendsto_const_nhds (fun n => (ps n).lipschitz.1.dist_le_mul _ p _ q)
  have a := cl.physical.tendsto_at (left_mem_Icc.mpr zero_le_one)
  have b := cl.physical.tendsto_at (right_mem_Icc.mpr zero_le_one)
  simp only [Flow.initial] at a
  simp only [Flow.last] at b
  refine ⟨(ps 0).duration,tendsto_nhds_unique a tendsto_const_nhds,
    tendsto_nhds_unique b tendsto_const_nhds,?_,?_⟩
  · apply LipschitzOnWith.absolutelyContinuousOnInterval
    rwa [uIcc_of_le zero_le_one]
  · exact fun _ p _ q h => le_of_tendsto_of_tendsto'
      (cl.physical.tendsto_at p) (cl.physical.tendsto_at q)
      (fun n => (ps n).mono.monotoneOn p q h)

theorem ac : AbsolutelyContinuousOnInterval m₁ 0 1 := by
  have i : LipschitzOnWith (T+M^2).toNNReal m₁ (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x p y q =>
      le_of_tendsto_of_tendsto' ((cl.energy.tendsto_at p).dist (cl.energy.tendsto_at q))
        tendsto_const_nhds (fun n => (ps n).lipschitz.2.dist_le_mul _ p _ q)
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  rwa [uIcc_of_le zero_le_one]

theorem initial : Tendsto (fun n => (ps n).energy 0) atTop (𝓝 (m₁ 0)) := by
  simpa only [Flow.clockEnergy,Flow.initial] using
    cl.energy.tendsto_at (left_mem_Icc.mpr zero_le_one)
theorem span : Tendsto (fun n => (ps n).span) atTop (𝓝 (T+m₁ 0-m₁ 1)) := by
  simpa only [Flow.clockEnergy,Flow.last,Flow.span] using
    (cl.initial.const_add T).sub (cl.energy.tendsto_at (right_mem_Icc.mpr zero_le_one))

theorem span_low : T≤T+m₁ 0-m₁ 1 :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds cl.span (fun n => (ps n).span_low)

theorem affine (i : s∈Icc 0 1) : m₁ s=m₁ 0+τ s-(T+m₁ 0-m₁ 1)*s := by
  apply tendsto_nhds_unique (cl.energy.tendsto_at i)
  exact ((cl.initial.add (cl.physical.tendsto_at i)).sub
    (cl.span.mul_const s)).congr' (Eventually.of_forall fun n => ((ps n).affine i).symm)

end Clocks
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.sum
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.lipschitz
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.derivative
#print axioms LengthGrowth.LongChords.Recovery.Material.extraction
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.scale
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.span
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.affine
