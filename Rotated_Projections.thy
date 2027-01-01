theory Rotated_Projections
  imports Stable_Algebras
begin

section \<open>A projection followed by a unitary\<close>

definition cut_then_rotate :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> bool \<Rightarrow> complex ^ 'd ^ 'd" where
  "cut_then_rotate W e b = adj W ** (if b then e else mat 1 - e)"

text \<open>We write $W=V^*$, so the Kraus operators are $Ve$ and $V(I-e)$.\<close>

lemma cut_then_rotate_channel:
  fixes W e :: "complex ^ 'd::finite ^ 'd"
  assumes W: "W ** adj W = mat 1" and e: "adj e = e" "e ** e = e"
  shows "channel (cut_then_rotate W e)" "unital (cut_then_rotate W e)"
proof -
  have W': "adj W ** W = mat 1" using W by (simp only: matrix_left_right_inverse)
  have f: "adj (mat 1 - e) = mat 1 - e" "(mat 1 - e) ** (mat 1 - e) = mat 1 - e" using e by (simp_all add: adj_minus mult_diff)
  have "adj (adj W ** f) ** (adj W ** f) = adj f ** (W ** adj W) ** f" for f :: "complex ^ 'd ^ 'd" by (simp add: adj_mult matrix_mul_assoc)
  thus "channel (cut_then_rotate W e)" using e f by (simp add: channel_def UNIV_bool cut_then_rotate_def W)
  have "(adj W ** f) ** adj (adj W ** f) = adj W ** (f ** adj f) ** W" for f :: "complex ^ 'd ^ 'd" by (simp add: adj_mult matrix_mul_assoc)
  hence "(\<Sum>b\<in>UNIV. cut_then_rotate W e b ** adj (cut_then_rotate W e b)) = adj W ** (e + (mat 1 - e)) ** W"
    using e f by (simp add: UNIV_bool cut_then_rotate_def) (simp add: mult_add mult_diff)
  thus "unital (cut_then_rotate W e)" using W' by (simp add: unital_def kraus_map_def)
qed

fun matrix_power :: "complex ^ 'd::finite ^ 'd \<Rightarrow> nat \<Rightarrow> complex ^ 'd ^ 'd" where
  "matrix_power W 0 = mat 1"
| "matrix_power W (Suc n) = W ** matrix_power W n"

lemma matrix_power_Suc: "matrix_power W (Suc n) = matrix_power W n ** W"
  by (induction n) (simp_all add: matrix_mul_assoc)

lemma commutant_step:
  assumes W: "W ** adj W = mat 1" and e: "adj e = e" "e ** e = e"
  shows "X \<in> commutant (power_system (cut_then_rotate W e) (Suc k)) \<longleftrightarrow>
    X ** e = e ** X \<and> adj W ** X ** W \<in> commutant (power_system (cut_then_rotate W e) k)"
proof -
  let ?A = "cut_then_rotate W e" and ?S = "power_system (cut_then_rotate W e)"
  have W': "adj W ** W = mat 1" using W by (simp only: matrix_left_right_inverse)
  note ch = cut_then_rotate_channel(1)[OF W e]
  have f: "adj (if b then e else mat 1 - e) = (if b then e else mat 1 - e)" for b using e(1) by (simp add: adj_minus)
  have g: "adj (?A b) ** T ** ?A c = (if b then e else mat 1 - e) ** (W ** T ** adj W) ** (if c then e else mat 1 - e)" for b c T
    unfolding cut_then_rotate_def adj_mult f adj_adj by (simp only: matrix_mul_assoc)
  have conj: "(adj W ** X ** W) ** T = T ** (adj W ** X ** W) \<longleftrightarrow> X ** (W ** T ** adj W) = (W ** T ** adj W) ** X" for T
  proof
    assume "(adj W ** X ** W) ** T = T ** (adj W ** X ** W)"
    hence "W ** ((adj W ** X ** W) ** T) ** adj W = W ** (T ** (adj W ** X ** W)) ** adj W" by simp
    hence "(W ** adj W) ** X ** (W ** T ** adj W) = (W ** T ** adj W) ** X ** (W ** adj W)" by (simp only: matrix_mul_assoc)
    thus "X ** (W ** T ** adj W) = (W ** T ** adj W) ** X" unfolding W by simp
  next
    assume "X ** (W ** T ** adj W) = (W ** T ** adj W) ** X"
    hence "adj W ** (X ** (W ** T ** adj W)) ** W = adj W ** ((W ** T ** adj W) ** X) ** W" by simp
    hence "(adj W ** X ** W) ** T ** (adj W ** W) = (adj W ** W) ** T ** (adj W ** X ** W)" by (simp only: matrix_mul_assoc)
    thus "(adj W ** X ** W) ** T = T ** (adj W ** X ** W)" unfolding W' by simp
  qed
  show ?thesis
  proof
    assume X: "X \<in> commutant (?S (Suc k))"
    have in_S: "adj (?A b) ** T ** ?A c \<in> ?S (Suc k)" if "T \<in> ?S k" for b c T using that by (rule power_system_sandwich)
    have "X ** e = e ** X"
    proof -
      have "adj (?A True) ** mat 1 ** ?A True = e" unfolding g using W e(2) by simp
      hence "e \<in> ?S (Suc k)" using in_S[OF one_in_power_system[OF ch], of True True] by simp
      thus ?thesis using X by (simp add: commutant_def)
    qed
    moreover have "(adj W ** X ** W) ** T = T ** (adj W ** X ** W)" if T: "T \<in> ?S k" for T
    proof -
      have "W ** T ** adj W = (\<Sum>b\<in>UNIV. \<Sum>c\<in>UNIV. adj (?A b) ** T ** ?A c)"
        unfolding g UNIV_bool by (simp add: mult_diff algebra_simps)
      also have "\<dots> \<in> ?S (Suc k)" by (intro mspace.subspace_sum[OF subspace_power_system] in_S T)
      finally show ?thesis unfolding conj using X by (simp add: commutant_def)
    qed
    ultimately show "X ** e = e ** X \<and> adj W ** X ** W \<in> commutant (?S k)" by (simp add: commutant_def)
  next
    assume X: "X ** e = e ** X \<and> adj W ** X ** W \<in> commutant (?S k)"
    have Xf: "X ** (if b then e else mat 1 - e) = (if b then e else mat 1 - e) ** X" for b using X by (simp add: mult_diff)
    have "X ** (adj (?A b) ** T ** ?A c) = (adj (?A b) ** T ** ?A c) ** X" if T: "T \<in> ?S k" for b c T
    proof -
      let ?b = "if b then e else mat 1 - e" and ?c = "if c then e else mat 1 - e" and ?Y = "W ** T ** adj W"
      have Y: "X ** ?Y = ?Y ** X" using X T unfolding conj[symmetric] by (simp add: commutant_def)
      have "X ** (?b ** ?Y ** ?c) = (X ** ?b) ** ?Y ** ?c" by (simp only: matrix_mul_assoc)
      also have "\<dots> = ?b ** (X ** ?Y) ** ?c" unfolding Xf by (simp only: matrix_mul_assoc)
      also have "\<dots> = ?b ** ?Y ** (X ** ?c)" unfolding Y by (simp only: matrix_mul_assoc)
      also have "\<dots> = ?b ** ?Y ** ?c ** X" unfolding Xf by (simp only: matrix_mul_assoc)
      finally show ?thesis unfolding g .
    qed
    hence "{adj (?A i) ** T ** ?A j |i j T. T \<in> ?S k} \<subseteq> commutant {X}" by (auto simp: commutant_def)
    hence "?S (Suc k) \<subseteq> commutant {X}" unfolding power_system.simps using commutant_algebra[of "{X}"] by (intro mspace.span_minimal) (auto simp: matrix_algebra_def)
    thus "X \<in> commutant (?S (Suc k))" by (auto simp: commutant_def)
  qed
qed

text \<open>So the commutant of $S_k$ consists of the matrices that commute with the projections onto $v_0,\dots,v_{k-1}$, where
$v_i=W^iv_0$.\<close>

theorem commutant_of_rotated_projections:
  assumes W: "W ** adj W = mat 1" and v: "cinner v v = 1"
  shows "X \<in> commutant (power_system (cut_then_rotate W (outer v v)) k) \<longleftrightarrow>
    (\<forall>i<k. X ** outer (matrix_power W i *v v) (matrix_power W i *v v) = outer (matrix_power W i *v v) (matrix_power W i *v v) ** X)"
proof (induction k arbitrary: X)
  case 0
  have "X ** mscale c (mat 1) = mscale c (mat 1) ** X" for c by (simp add: mult_mscale)
  thus ?case by (auto simp: commutant_def mspace.span_singleton)
next
  case (Suc k)
  have W': "adj W ** W = mat 1" using W by (simp only: matrix_left_right_inverse)
  have e: "adj (outer v v) = outer v v" "outer v v ** outer v v = outer v v" using v by (simp_all add: adj_outer outer_mult_outer vec_eq_iff)
  have "(adj W ** X ** W) ** outer u u = outer u u ** (adj W ** X ** W) \<longleftrightarrow> X ** outer (W *v u) (W *v u) = outer (W *v u) (W *v u) ** X" for u
  proof -
    have o: "W ** outer u u ** adj W = outer (W *v u) (W *v u)"
      unfolding matrix_outer using arg_cong[OF matrix_outer[of W u "W *v u"], of adj] by (simp add: adj_mult adj_outer)
    show ?thesis unfolding o[symmetric]
    proof
      assume "(adj W ** X ** W) ** outer u u = outer u u ** (adj W ** X ** W)"
      hence "W ** ((adj W ** X ** W) ** outer u u) ** adj W = W ** (outer u u ** (adj W ** X ** W)) ** adj W" by simp
      hence "(W ** adj W) ** X ** (W ** outer u u ** adj W) = (W ** outer u u ** adj W) ** X ** (W ** adj W)" by (simp only: matrix_mul_assoc)
      thus "X ** (W ** outer u u ** adj W) = (W ** outer u u ** adj W) ** X" unfolding W by simp
    next
      assume "X ** (W ** outer u u ** adj W) = (W ** outer u u ** adj W) ** X"
      hence "adj W ** (X ** (W ** outer u u ** adj W)) ** W = adj W ** ((W ** outer u u ** adj W) ** X) ** W" by simp
      hence "(adj W ** X ** W) ** outer u u ** (adj W ** W) = (adj W ** W) ** outer u u ** (adj W ** X ** W)" by (simp only: matrix_mul_assoc)
      thus "(adj W ** X ** W) ** outer u u = outer u u ** (adj W ** X ** W)" unfolding W' by simp
    qed
  qed
  thus ?case unfolding commutant_step[OF W e] Suc All_less_Suc2 by (simp add: matrix_vector_mul_assoc)
qed

end
