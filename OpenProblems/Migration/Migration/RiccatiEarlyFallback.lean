import Migration.RiccatiCertifiedRows
import Migration.JacobiTransportCertified

noncomputable section
namespace MigrationGeometry.NormalJacobi.RiccatiRows.EarlyFallback
open MigrationGeometry.JacobiTransport (certifiedRows)
abbrev TimeRow := MigrationGeometry.JacobiTransport.Row

def den : ℕ := 16*scale^4
def num (q : Row) := 29*(q.k+q.dk)^4+8*(q.w+q.dw)^2*scale^2

def extra (p : TimeRow × Row) : ℕ :=
  1000000*p.1.doseNum*(num p.2-den)/(p.1.doseDen*den)+1

def earlyRows : List (TimeRow × Row) := (certifiedRows.zip rows).take 92

/-- The first 46 source slabs and three later source slabs (219, 220, and 223),
each with its two physical subdivisions, in their original order. -/
def mixedRows : List (TimeRow × Row) := earlyRows ++
    ((certifiedRows.zip rows).drop 438).take 4 ++ ((certifiedRows.zip rows).drop 446).take 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_check : earlyRows.length=92 ∧ earlyRows.all (fun p=> decide (0<p.1.doseDen))=true ∧
    (earlyRows.map extra).sum=4515553 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mixed_check : mixedRows.length=98 ∧ mixedRows.all (fun p=>decide (0<p.1.doseDen))=true ∧
    (mixedRows.map extra).sum=5254375 := by decide +kernel

def envelope (q : Row) : ℝ := (num q:ℝ)/(den:ℝ)

theorem envelope_eq (q : Row) :
    envelope q=(29/16)*(val (q.k+q.dk))^4+(val (q.w+q.dw))^2/2 := by
  unfold envelope num den val
  push_cast
  have nz : (scale:ℝ)≠0 := by norm_num [scale]
  field_simp [nz]
  ring

/-- An upper limit for the universal (7/4)-square estimate on any trial
whose normalized curvature and first derivative satisfy this row. -/
theorem potential_le_envelope (q : Row) {K W : ℝ}
    (curv : |K|≤val (q.k+q.dk)) (grad : |W|≤val (q.w+q.dw)) :
    potential (7/4) K W 0 ≤ envelope q := by
  rw [potential_seven_fourths,envelope_eq]
  have h:=pow_le_pow_left₀ (abs_nonneg K) curv 4
  have j:=pow_le_pow_left₀ (abs_nonneg W) grad 2
  rw [sq_abs] at j
  rw [show |K|^4=(|K|^2)^2 by ring,sq_abs] at h
  linarith

def extraReal (p : TimeRow × Row) : ℝ := p.1.dose*max 0 (envelope p.2-1)

theorem row_bound (p : TimeRow × Row) (hd : 0<p.1.doseDen) :
    extraReal p ≤ (extra p:ℝ)/1000000 := by
  have nc : 0<den := by norm_num [den,scale]
  have pd : 0<(p.1.doseDen:ℝ) := by exact_mod_cast hd
  have dd : 0<(den:ℝ) := by exact_mod_cast nc
  by_cases cmp : den≤num p.2
  · have pos : 0≤envelope p.2-1 := by
      unfold envelope
      have h : (den:ℝ)≤(num p.2:ℝ) := by exact_mod_cast cmp
      linarith only [(one_le_div dd).mpr h]
    have n:=Nat.lt_mul_div_succ (1000000*p.1.doseNum*(num p.2-den)) (Nat.mul_pos hd nc)
    change 1000000*p.1.doseNum*(num p.2-den) < (p.1.doseDen*den)*extra p at n
    have h : (1000000:ℝ)*p.1.doseNum*((num p.2:ℝ)-(den:ℝ)) <
        (p.1.doseDen:ℝ)*(den:ℝ)*(extra p:ℝ) := by
      rw [←Nat.cast_sub cmp]
      exact_mod_cast n
    unfold extraReal
    rw [max_eq_right pos]
    unfold MigrationGeometry.JacobiTransport.Row.dose envelope
    apply (le_div_iff₀ (by norm_num)).mpr
    field_simp [pd.ne',dd.ne']
    linarith only [h]
  · have small : envelope p.2 ≤ 1 := by
      unfold envelope
      apply (div_le_one dd).mpr
      exact_mod_cast (le_of_not_ge cmp : num p.2 ≤ den)
    simp only [extraReal, max_eq_left (sub_nonpos.mpr small),mul_zero]
    positivity

private theorem sum_bound (s : List (TimeRow × Row)) (h : ∀p∈s,0<p.1.doseDen) :
    (s.map extraReal).sum ≤ ((s.map extra).sum:ℝ)/1000000 := by
  induction s with
  | nil => simp
  | cons a l ih =>
    have first:=row_bound a (h a (List.mem_cons_self ..))
    have rest:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    linarith

theorem early_excess_at_most : (earlyRows.map extraReal).sum ≤ (4515553:ℝ)/1000000 := by
  have h:=sum_bound earlyRows (fun p hp=>of_decide_eq_true (List.all_eq_true.mp finite_check.2.1 p hp))
  rw [finite_check.2.2] at h
  norm_num at h ⊢
  exact h

theorem mixed_excess_at_most : (mixedRows.map extraReal).sum ≤ (5254375:ℝ)/1000000 := by
  have h:=sum_bound mixedRows (fun p hp=>of_decide_eq_true (List.all_eq_true.mp mixed_check.2.1 p hp))
  rw [mixed_check.2.2] at h
  norm_num at h ⊢
  exact h

private theorem gain128 {u x : ℝ} (hu' : u ≤ 128*x) (hx : x<1) :
    Real.exp u ≤ (1/(1-x))^128 := by
  have one := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at one
  have prod : (1-x)*Real.exp x ≤ 1 := by
    apply (le_div_iff₀ (Real.exp_pos x)).mp
    rw [one_div]
    linarith only [one]
  have first : Real.exp x ≤ 1/(1-x) := by
    apply (le_div_iff₀ (sub_pos.mpr hx)).mpr
    simpa only [mul_comm] using prod
  calc Real.exp u ≤ Real.exp (128*x) := Real.exp_le_exp.mpr hu'
       _ = (Real.exp x)^128 := Real.exp_nat_mul x 128
       _ ≤ (1/(1-x))^128 := pow_le_pow_left₀ (Real.exp_pos x).le first 128

/-- Every portion of the early excess amplifies a positive source by less than 100. -/
theorem segment_gain {u : ℝ} (hu : u ≤ (earlyRows.map extraReal).sum) : Real.exp u < 100 := by
  let x : ℝ := (4515553/1000000)/128
  have h:=hu.trans early_excess_at_most
  exact (gain128 (x:=x) (by dsimp [x]; linarith only [h]) (by norm_num [x])).trans_lt (by norm_num [x])

theorem mixed_segment_gain {u : ℝ} (hu : u ≤ (mixedRows.map extraReal).sum) : Real.exp u < 214 := by
  let x : ℝ := (5254375/1000000)/128
  have h:=hu.trans mixed_excess_at_most
  exact (gain128 (x:=x) (by dsimp [x]; linarith only [h]) (by norm_num [x])).trans_lt (by norm_num [x])

end MigrationGeometry.NormalJacobi.RiccatiRows.EarlyFallback
#print axioms MigrationGeometry.NormalJacobi.RiccatiRows.EarlyFallback.early_excess_at_most
#print axioms MigrationGeometry.NormalJacobi.RiccatiRows.EarlyFallback.segment_gain
#print axioms MigrationGeometry.NormalJacobi.RiccatiRows.EarlyFallback.mixed_segment_gain
