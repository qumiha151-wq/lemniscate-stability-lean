import Migration.ClockworkContact

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

variable (P : ℕ → Panel) (k : ℕ → ℝ) (G : Test)

/-- Chronology includes earlier panels and all earlier launches of
the current panel. No condition on the launch under test is included. -/
structure Before (j : ℕ) (a : ℝ) : Prop where
  complete : ∀ i < j, ∀ v ∈ Icc 0 (P i).S, AllSlices P G i v
  prefix_ : ∀ v ∈ Ico 0 a, AllSlices P G j v

def Guarded : Test := fun j i z =>
  G j i z ∧ |(P j).measureAt z.1 ((P i).t z.2) - (P i).measureAt z.2 ((P i).t z.2)| < 1/400

def Supports : Prop :=
  ∀ j ≤ 453, ∀ a ∈ Ioo 0 (P j).S, AllSlices P G j a →
    ∀ i ≤ j, ∀ s ∈ Ioo 0 (P i).S, (i = j → s < a) →
      Square.Matches ((P j).orbit a ((P j).t a - (P i).t s)) (k i)

variable {P k G} {j : ℕ} {a : ℝ}

theorem open_guard {i : ℕ} (o : IsOpen {z | G j i z}) :
    IsOpen {z | Guarded P G j i z} := by
  have t := (P i).st.continuous.comp (continuous_snd (X:=ℝ))
  have f := (P j).measureAt_cont.comp (continuous_fst.prodMk t)
  have g := (P i).measureAt_cont.comp (continuous_snd.prodMk t)
  exact o.inter (isOpen_lt (f.sub g).abs continuous_const)

theorem AllSlices.extract (h : AllSlices P (Guarded P G) j a) :
    AllSlices P G j a ∧ Safe P j a :=
  ⟨fun i hi s hs w => (h i hi s hs w).1, fun i hi s hs w => (h i hi s hs w).2⟩

theorem Plan.observe (p : Plan P k) (pos : ∀ i ≤ 453, 0 < k i)
    (fit : Supports P k G) (hj : j ≤ 453) (ha : a ∈ Ioo 0 (P j).S)
    (g : AllSlices P (Guarded P G) j a) : Tracked P k j a := by
  obtain ⟨sh,safe⟩ := g.extract
  have near := p.within hj ha safe
  have one (i : ℕ) (hi : i ≤ j) (s : ℝ) (hs : s ∈ Ioo 0 (P i).S) (w : i = j → s < a) :
      Controls ((P j).orbit a ((P j).t a - (P i).t s)) (rate (k i) / (P i).ρ s ^ 4) := by
    obtain ⟨sm,reg,per,un⟩ := (P j).orbit_regular_all a (sub_pos.mpr (p.age hi hj hs ha w))
    have rp := (P i).hr s (Ioo_subset_Icc_self hs)
    apply (fit j hj a ha sh i hi s hs w).controls sm reg per un (pos i (hi.trans hj)) rp
    exact (mul_le_mul_of_nonneg_left (by norm_num) (mul_pos period_pos rp).le).trans
      (near i hi s hs w).1
  apply p.track hj ha
  · intro s hs
    exact one j le_rfl s ⟨hs.1,hs.2.trans ha.2⟩ (fun _ => hs.2)
  · intro i hi s hs
    exact one i hi.le s hs (fun e => False.elim (hi.ne e))


theorem Plan.protected (p : Plan P k) (pos : ∀ i ≤ 453, 0 < k i)
    (fit : Supports P k G) (hj : j ≤ 453) (ha : a ∈ Icc 0 (P j).S)
    (h : Before P (Guarded P G) j a) : Prior P k j a ∧ Safe P j a := by
  have q : Prior P k j a := by
    constructor
    · intro i hi v hv
      exact p.observe pos fit (by omega) hv (h.complete i hi v (Ioo_subset_Icc_self hv))
    · intro v hv
      exact p.observe pos fit hj ⟨hv.1,hv.2.trans_le ha.2⟩ (h.prefix_ v ⟨hv.1.le,hv.2⟩)
  refine ⟨q,?_⟩
  intro i hi s hs sub
  exact (p.compare hi hj hs ha sub q).trans_lt (by linarith only [cumulative_le hj])

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.open_guard
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.AllSlices.extract
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.observe
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.protected
