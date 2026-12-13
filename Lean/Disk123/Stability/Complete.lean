import Disk123.Stability.Trim

/-! Saturate by adding only unit disks, as in the inner periodization
of the paper. The choice of the new disks is deliberately nonunique. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Disk123.Trim

variable {L : ℝ} {s : Finset Disk}

lemma add_one (p : Periodic L s) (hL : 2 ≤ L) (hole : ¬ Saturated L s) :
    ∃ a : Disk, a.r=1 ∧ a ∉ s ∧ Periodic L (insert a s) := by
  obtain ⟨a,ha,hp⟩ := p.extend_once hL hole
  let q : Disk := ⟨a.x,a.y,1⟩
  have hx := mem_insert_self a s
  have h := hp.inside a hx
  have low := radius_ge h.1
  have b (x : Disk) (u : x ∈ s) : a ≠ x := fun eq => ha (eq ▸ u)
  have g (x : Disk) (u : x ∈ s) : (1+x.r)^2 ≤ (a.r+x.r)^2 :=
    pow_le_pow_left₀ (by linarith [radius_ge (p.inside x u).1]) (by linarith) _
  refine ⟨q,rfl,?_,?_,?_⟩
  · intro u
    have e := hp.apart a hx q (mem_insert_of_mem u) 0 0 (Or.inl (b q u))
    norm_num [q,distSq] at e
    nlinarith only [low,e]
  · intro x u
    rcases mem_insert.mp u with rfl|v
    · exact ⟨Or.inl rfl,h.2⟩
    · exact p.inside x v
  · intro x u y v m n r
    rcases mem_insert.mp u with rfl|u <;> rcases mem_insert.mp v with rfl|v
    · have f := hp.apart a hx a hx m n (by simpa using r)
      exact le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1)
        (add_le_add low low) _) f
    · exact (g y v).trans (hp.apart a hx y (mem_insert_of_mem v) m n (Or.inl (b y v)))
    · rw [add_comm]
      have k := hp.apart x (mem_insert_of_mem u) a hx m n (Or.inl (b x u).symm)
      rw [add_comm x.r] at k
      exact (g x u).trans k
    · exact p.apart x u y v m n r

theorem complete (p : Periodic L s) (hL : 2 ≤ L) :
    ∃ t : Finset Disk, s ⊆ t ∧ (∀ a ∈ t \ s, a.r=1) ∧ Periodic L t ∧ Saturated L t := by
  let P := fun n : ℕ => ∃ t : Finset Disk, s ⊆ t ∧
    (∀ a ∈ t \ s, a.r=1) ∧ Periodic L t ∧ t.card = n
  have spec : P s.card := ⟨s,Subset.rfl,by simp,p,rfl⟩
  obtain ⟨t,sub,one,per,card⟩ := Nat.findGreatest_spec p.card_bound spec
  refine ⟨t,sub,one,per,?_⟩
  by_contra hole
  obtain ⟨a,r,ha,hp⟩ := add_one per hL hole
  have z (b : Disk) (m : b ∈ insert a t \ s) : b.r=1 := by
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    rcases mem_insert.mp u with rfl|u
    · exact r
    · exact one b (mem_sdiff.mpr ⟨u,v⟩)
  have h : P (insert a t).card := ⟨insert a t,sub.trans (subset_insert a t),z,hp,rfl⟩
  have hh := Nat.le_findGreatest hp.card_bound h
  rw [card_insert_of_notMem ha] at hh
  omega

end Disk123.Trim
