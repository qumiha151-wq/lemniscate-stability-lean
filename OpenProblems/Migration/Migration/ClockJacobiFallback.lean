import Migration.ClockJacobiCertified
import Migration.RiccatiEarlyFallback

noncomputable section
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.JacobiTransport
open MigrationGeometry.NormalJacobi.RiccatiRows (rows)
open MigrationGeometry.NormalJacobi.RiccatiRows.EarlyFallback (mixedRows extraReal envelope mixed_segment_gain)
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion

deriving instance DecidableEq for MigrationGeometry.NormalJacobi.RiccatiRows.Row

private def mixedPair (i : ℕ) :=
  if (i < 92) ∨ (438 ≤ i ∧ i < 442) ∨ (446 ≤ i ∧ i < 448) then
    (certifiedRows.zip rows)[i]? else none

/-- The 98 chosen rows use their actual normalized potential envelope. -/
def fallbackMultiplier (i : ℕ) : ℝ :=
  1+((mixedPair i).map (fun p=>max 0 (envelope p.2-1))).getD 0

private def excess (n : ℕ) : ℝ := (((List.range n).filterMap mixedPair).map extraReal).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selected : (List.range 454).filterMap mixedPair=mixedRows := by decide +kernel

private theorem dose_nonneg (row : JacobiTransport.Row) : 0≤row.dose := by unfold JacobiTransport.Row.dose; positivity

private theorem cumulative_nonneg (n : ℕ) : 0≤excess n := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp hx
  exact mul_nonneg (dose_nonneg _) (le_max_left _ _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem split_excess (i : ℕ) (hi : i<certifiedRows.length) :
    certifiedRows[i].dose*fallbackMultiplier i≤certifiedRows[i].dose+excess (i+1)-excess i := by
  simp only [excess,List.range_succ,List.filterMap_append,List.map_append,List.sum_append]
  unfold fallbackMultiplier
  cases E : mixedPair i with
  | none=>simp [E]
  | some p=>
    have get : (certifiedRows.zip rows)[i]?=some p := by
      unfold mixedPair at E
      split at E
      · exact E
      · contradiction
    obtain ⟨h,eq⟩:=List.getElem?_eq_some_iff.mp get
    have first : certifiedRows[i]=p.1 := by
      have H:=congrArg Prod.fst eq
      simpa only [List.getElem_zip] using H
    simp only [List.filterMap_cons,E,List.filterMap_nil,Option.map_some,Option.getD_some,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have d : certifiedRows[i].dose=p.1.dose:=congrArg JacobiTransport.Row.dose first
    unfold extraReal
    linarith only [congrArg (fun z : ℝ=>z*max 0 (envelope p.2-1)) d]

/-- With the 98-row fallback and the other rows at their original rates,
the actual integral of the true normalized terminal norms is below
214 times the original certified scalar upper. -/
theorem clockedLaunch_mixed_terminal {J : Set ℝ} (B : ℝ→SmoothPeriodicImmersion J)
    (θ : ℝ→ℝ) (knot : ℕ→ℝ) (slab : ∀i (hi : i<certifiedRows.length),
      ClockSlabGeometry B θ (knot 0) (knot i) (knot (i+1)) certifiedRows[i] (fallbackMultiplier i)) :
    integratedLaunchNorm B θ (knot 0) (knot 454) <
      214*((14408756135625479947076721029757:ℝ)/10^40) := by
  have h:=clockedLaunch_terminal_with_excess B θ knot fallbackMultiplier excess cumulative_nonneg slab split_excess
  have eq : excess 454=(mixedRows.map extraReal).sum := congrArg (fun l=>(l.map extraReal).sum) selected
  have gain:=mixed_segment_gain eq.le
  rw [mul_comm (214:ℝ)]
  exact lt_of_le_of_lt h (mul_lt_mul_of_pos_left gain (by norm_num))

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.clockedLaunch_mixed_terminal
