import Disk123.Rigidity.Perfect

/-! The two possible angles are encoded by rational rotations of
a vector. This avoids any branch choices for arguments. -/
noncomputable section
open Real Disk123.Power
namespace Disk123.Rigidity

def vec (a b : Disk) := basePoint b - basePoint a
def spin (x : Point) (u v : ℝ) : Point := (u*x.1-v*x.2,v*x.1+u*x.2)
def up (x : Point) := spin x (7/25) (24/25)
def back (x : Point) := spin x (-7/25) (24/25)
def Step (x y : Point) := y = up x ∨ y = back x

lemma vec_flip (a b : Disk) : vec b a = -vec a b := by simp [vec]
lemma vec_next (a b c : Disk) : vec b c = vec a c - vec a b := by simp [vec]
lemma vec_chain (a b c : Disk) : vec a c = vec a b + vec b c := by simp [vec]
lemma disk_eq {a b : Disk} (v : basePoint a = basePoint b) (r : a.r = b.r) : a = b := by
  cases a;cases b;simpa [basePoint,and_assoc] using And.intro v r
lemma disk_eq_vec {a b c : Disk} (v : vec a b = vec a c) (r : b.r = c.r) : b = c :=
  disk_eq (by simpa [vec] using v) r

lemma spin_one (x : Point) : spin x 1 0 = x := by simp [spin]
lemma spin_neg (x : Point) (a b : ℝ) : spin (-x) a b = -spin x a b := by
  ext <;> simp [spin] <;> ring
lemma spin_spin (x : Point) (a b c d : ℝ) : spin (spin x a b) c d =
    spin x (a*c-b*d) (a*d+b*c) := by ext <;> simp [spin] <;> ring
lemma Q_spin (x : Point) (a b : ℝ) : Q (spin x a b) = (a^2+b^2)*Q x := by
  simp [spin,Q_eq];ring
lemma cut_spin (x : Point) (a b : ℝ) : cut x (spin x a b) = b*Q x := by
  simp [spin,cut,Q_eq];ring
lemma dot_spin (x : Point) (a b : ℝ) : dot x (spin x a b) = a*Q x := by
  simp [spin,dot,Q];ring

variable {x y : Point}
lemma Step.norm (h : Step x y) : Q y = Q x := by
  rcases h with rfl|rfl <;> norm_num [up,back,Q_spin]
lemma Step.det (h : Step x y) (p : Q x = 25) : cut x y = 24 := by
  rcases h with rfl|rfl <;> norm_num [up,back,cut_spin,p]
lemma Step.turn (h : Step x y) : Step (-y) x := by
  rcases h with rfl|rfl
  · right;unfold up back;rw [spin_neg,spin_spin];ext <;> norm_num [spin]
  · left;unfold up back;rw [spin_neg,spin_spin];ext <;> norm_num [spin]
lemma Step.next (h : Step x y) : Step y (-x) := by
  rcases h with rfl|rfl
  · right;unfold up back;rw [spin_spin];ext <;> norm_num [spin]
  · left;unfold up back;rw [spin_spin];ext <;> norm_num [spin]

lemma decompose (x y : Point) : Q x • y = spin x (dot x y) (cut x y) := by
  ext <;> simp [spin,Q,dot,cut] <;> ring

lemma coordinates {r u v : ℝ} (pos : 0 < r) (p : Q x = r) (a : dot x y = u*r)
    (b : cut x y = v*r) : y = spin x u v := by
  have f := decompose x y
  rw [p,a,b] at f
  have g : r • y = r • spin x u v := by rw [f];ext <;> simp [spin] <;> ring
  exact smul_right_injective _ pos.ne' g

lemma two_lengths {r s t u v : ℝ} (pos : 0 < r) (p : Q x = r) (q : Q y = s)
    (z : Q (y-x) = t) (a : 0 < cut x y) (b : r+s-t = 2*(u*r))
    (c : u^2+v^2 = s/r) (d : 0 < v) : y = spin x u v := by
  rw [Q_sub,dot_swap y x] at z
  have f : dot x y = u*r := by linarith only [z,p,q,b]
  apply coordinates pos p f
  have e := cross_dot_identity x y
  rw [p,q,f] at e
  rw [eq_div_iff pos.ne'] at c
  have k : cut x y ^ 2 = (v*r)^2 := by
    linear_combination e - r*c
  nlinarith only [a,k,mul_pos d pos]

variable {a b c : Disk}
lemma Corner.shape (h : Corner a b c) (u v : ℝ)
    (p : 0 < (a.r+b.r)^2)
    (d : (a.r+b.r)^2+(a.r+c.r)^2-(b.r+c.r)^2=2*(u*(a.r+b.r)^2))
    (k : u^2+v^2=(a.r+c.r)^2/(a.r+b.r)^2) (z : 0 < v) :
    vec a c = spin (vec a b) u v :=
  two_lengths p h.ab h.ac (by rw [← vec_next];exact h.bc) h.left d k z

def mixed (a b : Disk) : Prop := (a.r=3 ∧ b.r=2) ∨ (a.r=2 ∧ b.r=3)
lemma mixed.symm (h : mixed a b) : mixed b a := by
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inr ⟨y,x⟩
  · exact Or.inl ⟨y,x⟩
lemma mixed.add (h : mixed a b) : a.r+b.r=5 := by
  rcases h with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> norm_num

end Disk123.Rigidity
