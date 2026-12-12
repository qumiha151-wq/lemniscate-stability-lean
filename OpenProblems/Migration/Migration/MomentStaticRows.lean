import Migration.MomentClip
import Migration.MomentScan00

/-! Only the time-zero row can contribute to a static comparison. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent Launch.Slab000 CrossRaw
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 1200000

private theorem support_time {k : ℤ×ℤ} {a : Raw} {z : ℂ}
    (hk : k ∈ (cell a z).support) : k.1.natAbs = a.time := by
  unfold cell at hk
  split at hk
  · rename_i h
    rw [(pair_support hk).1,h]
    rfl
  · rcases Finset.mem_union.mp (Finsupp.support_add hk) with h|h <;>
      rw [(pair_support h).1] <;> simp

private theorem row_time {k : ℤ×ℤ} {l : List Raw} {f : Raw → ℂ}
    (hk : k ∈ (row f l).support) : ∃ a∈l, k.1.natAbs=a.time := by
  induction l with
  | nil => simp [row] at hk
  | cons a l ih =>
    rw [row_cons] at hk
    rcases Finset.mem_union.mp (Finsupp.support_add hk) with h|h
    · exact ⟨a,List.mem_cons_self,support_time h⟩
    · obtain ⟨b,hb,e⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,e⟩

private theorem tail_later {i : ℕ} (hi : 0 < i) {ls : List (List Raw)}
    (idx : indexedTimes i ls=true) : ∀ a∈ls.flatten, a.time ≠ 0 := by
  induction ls generalizing i with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp idx
    intro a ha
    rcases List.mem_append.mp ha with e|e
    · rw [beq_iff_eq.mp (List.all_eq_true.mp head a e)]; exact hi.ne'
    · exact ih (Nat.succ_pos i) tail a e

private theorem row_split (l : List Raw) (ls : List (List Raw))
    (idx : indexedTimes 0 (l::ls)=true) (f : Raw → ℂ) :
    Static (row f l) ∧
    (∀ k ∈ (row f ls.flatten).support, k.1 ≠ 0) ∧
    Disjoint (row f l).support (row f ls.flatten).support := by
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp idx
  have h : Static (row f l) := by
    intro k hk
    obtain ⟨a,ha,e⟩ := row_time hk
    rw [beq_iff_eq.mp (List.all_eq_true.mp head a ha)] at e
    exact Int.natAbs_eq_zero.mp e
  have t : ∀ k∈(row f ls.flatten).support, k.1≠0 := by
    intro k hk e
    obtain ⟨a,ha,b⟩ := row_time hk
    exact tail_later (Nat.succ_pos 0) tail a ha (by rw [←b,e]; rfl)
  exact ⟨h,t,Finset.disjoint_left.mpr fun _ x y => t _ y (h _ x)⟩

private theorem fix_first {l : List Raw} {ls : List (List Raw)}
    (idx : indexedTimes 0 (l::ls)=true) (f : Raw → ℂ) :
    staticPart (row f (l::ls).flatten) = row f l := by
  obtain ⟨h,t,d⟩ := row_split l ls idx f
  rw [List.flatten_cons,row_append,staticPart,Finsupp.sum_add_index_of_disjoint d]
  have vanish : (row f ls.flatten).sum (fun k z =>
      if k.1=0 then Finsupp.single k z else (0:Series))=0 := by
    unfold Finsupp.sum
    exact Finset.sum_eq_zero fun k hk => if_neg (t k hk)
  rw [vanish,add_zero]
  calc
    _ = (row f l).sum (fun k z => Finsupp.single k z) :=
      Finsupp.sum_congr fun k hk => if_pos (h k hk)
    _ = _ := by simp

private theorem clip_first {l : List Raw} {ls : List (List Raw)}
    (idx : indexedTimes 0 (l::ls)=true) (ord : List.Pairwise (fun a b : Raw => a.space<b.space) l) :
    clipped (row (jet 1) (l::ls).flatten) = row short l := by
  obtain ⟨_,t,d⟩ := row_split l ls idx (jet 1)
  have ht : ∀ a∈l, a.time=0 := fun a ha =>
    beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp idx).1 a ha)
  rw [List.flatten_cons,row_append,clipped,Finsupp.sum_add_index_of_disjoint d,
    ←clip_row l ht ord]
  change clipped _ + clipped _ = _
  rw [add_eq_left]
  unfold clipped Finsupp.sum
  apply Finset.sum_eq_zero
  intro k hk
  exact if_neg (fun e => t k hk e.1)

private theorem first_only (f g : Raw → ℂ) (head : ∀ a : Raw, a.time=0 → f a=g a)
    (tail : ∀ a : Raw, a.time≠0 → f a=0) {l : List Raw} {ls : List (List Raw)}
    (idx : indexedTimes 0 (l::ls)=true) : row f (l::ls).flatten=row g l := by
  obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp idx
  rw [List.flatten_cons,row_append]
  have ht : row f ls.flatten = 0 := by
    have zero : ∀ v : List Raw, (∀ a∈v, a.time≠0) → row f v=0 := by
      intro v hv
      induction v with
      | nil => rfl
      | cons a l ih =>
        obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hv
        rw [row_cons,tail a ha,cell_zero,ih hb,zero_add]
    exact zero _ (tail_later (Nat.succ_pos 0) t)
  rw [ht,add_zero]
  unfold row
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [head a (beq_iff_eq.mp (List.all_eq_true.mp h a ha))]

def remaining := [angleT1,angleT2,angleT3,angleT4,angleT5,angleT6,angleT7,angleT8,angleT9,angleT10]

theorem fixed_eq : fixedSecond = row (jet 2) angleT0 := by
  rw [fixedSecond,second_eq]
  exact fix_first (l:=angleT0) (ls:=remaining) angle_times (jet 2)

theorem selected_eq : shortSlope = row short angleT0 := by
  rw [shortSlope,slope_eq]
  exact clip_first (l:=angleT0) (ls:=remaining) angle_times bandT0.sorted

theorem selected_all : shortSlope = row short angle := by
  rw [selected_eq]
  exact (first_only short short (fun _ _ => rfl)
    (by intro a e; simp [short,pr,pi,active,e,gauss]) (l:=angleT0) (ls:=remaining)
      angle_times).symm

theorem gap_eq : slopeSeries-shortSlope = row gap angle := by
  rw [slope_eq,selected_all,row_sub]
  rfl

theorem fixed_all : fixedSecond = row stat angle := by
  rw [fixed_eq]
  exact (first_only stat (jet 2) (by intro a e; simp [stat,e])
    (by intro a e; simp [stat,e]) (l:=angleT0) (ls:=remaining) angle_times).symm

theorem rest_eq : secondSeries-fixedSecond = row rest angle := by
  rw [second_eq,fixed_all,row_sub]
  have e : (fun a => jet 2 a-stat a) = rest := by
    funext a
    by_cases h : a.time=0 <;> simp [stat,rest,h]
  rw [e]

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.selected_all
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.rest_eq
