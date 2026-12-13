import Disk123.Rigidity.Tilt

/-!
Complete every directed 23 contact to its left-hand rhombus.
Only four rational configurations occur.
-/
noncomputable section
open Real Disk123.Power
namespace Disk123.Rigidity

variable {P : Set Disk} {a b c d k : Disk} {x : Point}

def Filled (P : Set Disk) (a b : Disk) (y : Point) :=
  ∃ k ∈ P, k.r=1 ∧ vec a k = (1/2:ℝ) • (vec a b+y)

def Tile (P : Set Disk) (a b : Disk) :=
  ∃ c ∈ P, ∃ d ∈ P, c.r=b.r ∧ d.r=a.r ∧ Step (vec a b) (vec a c) ∧
    vec b d = vec a c ∧ (Filled P a b (vec a c) ∨
      (a.r=3 ∧ vec a c = back (vec a b)) ∨ (a.r=2 ∧ vec a c = up (vec a b)))

lemma third_radius (g : IsPacking P) (hk : k ∈ P) (h : Corner a b k) (t : mixed a b) :
    k.r = 1 ∨ k.r = 3 := by
  have p := h.kind
  rcases g.size k hk with x|x|x
  · exact Or.inl x
  · rcases t with ⟨i,j⟩|⟨i,j⟩ <;> norm_num [other,i,j,x] at p
  · exact Or.inr x

lemma small_tile (g : IsPacking P) (t : mixed a b)
    (hc : c ∈ P) (hd : d ∈ P) (hk : k ∈ P) (u : Corner a b k) (v : Corner a k c)
    (w : Corner k b d) (f : k.r = 1) : Tile P a b := by
  have cr : c.r = b.r := by
    have p := v.kind
    rcases t with ⟨i,j⟩|⟨i,j⟩ <;> rcases g.size c hc with z|z|z <;>
      norm_num [other,i,j,f,z] at p <;> simp [z,j]
  have dr : d.r = a.r := by
    have p := w.kind
    rcases t with ⟨i,j⟩|⟨i,j⟩ <;> rcases g.size d hd with z|z|z <;>
      norm_num [other,i,j,f,z] at p <;> simp [z,i]
  refine ⟨c,hc,d,hd,cr,dr,?_⟩
  rcases t with ⟨i,j⟩|⟨i,j⟩
  · have x : vec a k = spin (vec a b) (16/25) (12/25) := by
      apply Corner.shape u (16/25) (12/25) <;> norm_num [i,j,f]
    have y : vec a c = spin (vec a k) 1 (3/4) := by
      apply Corner.shape v 1 (3/4) <;> norm_num [i,f,(cr.trans j)]
    have z : vec k d = spin (vec k b) 0 (4/3) := by
      apply Corner.shape w 0 (4/3) <;> norm_num [f,j,(dr.trans i)]
    refine ⟨Or.inl ?_,?_,Or.inl ⟨k,hk,f,?_⟩⟩
    · rw [y,x];ext <;> simp [up,spin] <;> ring
    · rw [vec_next a b d,vec_chain a k d,z,vec_next a k b,y,x]
      ext <;> simp [spin] <;> ring
    · rw [y,x];ext <;> simp [spin] <;> ring
  · have x : vec a k = spin (vec a b) (9/25) (12/25) := by
      apply Corner.shape u (9/25) (12/25) <;> norm_num [i,j,f]
    have y : vec a c = spin (vec a k) 1 (4/3) := by
      apply Corner.shape v 1 (4/3) <;> norm_num [i,f,(cr.trans j)]
    have z : vec k d = spin (vec k b) 0 (3/4) := by
      apply Corner.shape w 0 (3/4) <;> norm_num [f,j,(dr.trans i)]
    refine ⟨Or.inr ?_,?_,Or.inl ⟨k,hk,f,?_⟩⟩
    · rw [y,x];ext <;> simp [back,spin] <;> ring
    · rw [vec_next a b d,vec_chain a k d,z,vec_next a k b,y,x]
      ext <;> simp [spin] <;> ring
    · rw [y,x];ext <;> simp [spin] <;> ring

lemma large_tile (g : IsPacking P) (f : Perfect P) (ha : a ∈ P) (hb : b ∈ P) (t : mixed a b)
    (hk : k ∈ P) (u : Corner a b k) (p : k.r = 3) : Tile P a b := by
  rcases t with ⟨i,j⟩|⟨i,j⟩
  · obtain ⟨c,hc,v⟩ := (f a ha).2 k hk u.ac
    have cr : c.r=2 := by
      have e := v.kind
      rcases g.size c hc with s|s|s <;> norm_num [other,i,p,s] at e
      exact s
    have x : vec a k = spin (vec a b) (18/25) (24/25) := by
      apply Corner.shape u (18/25) (24/25) <;> norm_num [i,j,p]
    have y : vec a c = spin (vec a k) (1/2) (2/3) := by
      apply Corner.shape v (1/2) (2/3) <;> norm_num [i,p,cr]
    have z : vec a c = back (vec a b) := by rw [y,x]; ext <;> simp [back,spin] <;> ring
    refine ⟨c,hc,k,hk,cr.trans j.symm,p.trans i.symm,Or.inr z,?_,Or.inr (Or.inl ⟨i,z⟩)⟩
    rw [vec_next a b k,x,z];ext <;> simp [back,spin] <;> ring
  · obtain ⟨d,hd,w⟩ := (f k hk).2 b hb u.bc.symm
    have dr : d.r=2 := by
      have e := w.kind
      rcases g.size d hd with s|s|s <;> norm_num [other,j,p,s] at e
      exact s
    have x : vec a k = up (vec a b) := by
      apply Corner.shape u (7/25) (24/25) <;> norm_num [i,j,p]
    have y : vec k d = spin (vec k b) (1/2) (2/3) := by
      apply Corner.shape w (1/2) (2/3) <;> norm_num [p,j,dr]
    refine ⟨k,hk,d,hd,p.trans j.symm,dr.trans i.symm,Or.inl x,?_,Or.inr (Or.inr ⟨i,x⟩)⟩
    rw [vec_next a b d,vec_chain a k d,y,vec_next a k b,x]
    ext <;> simp [up,spin] <;> ring

theorem tile (g : IsPacking P) (f : Perfect P) (ha : a ∈ P) (hb : b ∈ P) (t : mixed a b)
    (u : touch a b) : Tile P a b := by
  obtain ⟨k,hk,z⟩ := (f a ha).2 b hb u
  rcases third_radius g hk z t with e|e
  · obtain ⟨c,hc,y⟩ := (f a ha).2 k hk z.ac
    obtain ⟨d,hd,w⟩ := (f k hk).2 b hb z.bc.symm
    exact small_tile g t hc hd hk z y w e
  · exact large_tile g f ha hb t hk z e

end Disk123.Rigidity
