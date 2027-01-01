theory Two_Powers_Dimension_Three
  imports Two_Dimensional_First_System
begin

section \<open>Two powers are not enough on $M_3$\<close>

definition line_cut :: "complex ^ 3 ^ 3 \<Rightarrow> complex ^ 3 \<Rightarrow> bool \<Rightarrow> complex ^ 3 ^ 3" where
  "line_cut V x b = (if b then outer (V *v x) x else V - outer (V *v x) x)"

lemma line_cut_unitary:
  assumes V: "adj V ** V = mat 1" and x: "cinner x x = 1"
  shows "unitary_and_line (line_cut V x) V x"
proof -
  let ?L = "outer (V *v x) x"
  have V': "V ** adj V = mat 1" using V matrix_left_right_inverse by blast
  have iso: "cinner (V *v x) (V *v x) = 1" using V x by (simp add: cinner_adj_right[symmetric] matrix_vector_mul_assoc)
  have LL: "adj ?L ** ?L = outer x x" unfolding adj_outer outer_mult_outer iso by (simp add: outer_def)
  have VL: "adj V ** ?L = outer x x" unfolding matrix_outer by (simp add: matrix_vector_mul_assoc V)
  have LV: "adj ?L ** V = outer x x"
  proof -
    have "adj ?L ** V = adj (adj V ** ?L)" by (simp add: adj_mult)
    thus ?thesis unfolding VL adj_outer .
  qed
  have "channel (line_cut V x)" unfolding channel_def line_cut_def
    by (simp add: UNIV_bool adj_sub mult_diff V LL VL LV)
  moreover have "?L \<in> kraus_space (line_cut V x)" using kraus_in_space[of "line_cut V x" True] by (simp add: line_cut_def)
  moreover have "V \<in> kraus_space (line_cut V x)"
    using kraus_space_add[OF kraus_in_space[of "line_cut V x" True] kraus_in_space[of "line_cut V x" False]] by (simp add: line_cut_def)
  moreover have "\<exists>a b. line_cut V x i = mscale a V + mscale b ?L" for i
  proof (cases i)
    case True
    have "line_cut V x i = mscale 0 V + mscale 1 ?L" using True by (simp add: line_cut_def)
    thus ?thesis by blast
  next
    case False
    have "line_cut V x i = mscale 1 V + mscale (- 1) ?L" using False by (simp add: line_cut_def)
    thus ?thesis by blast
  qed
  ultimately show ?thesis unfolding unitary_and_line_def using x V V' by blast
qed

definition swap_matrix :: "complex ^ 3 ^ 3" where
  "swap_matrix = vector [vector [0, 1, 0], vector [1, 0, 0], vector [0, 0, 1]]"

definition rotated_matrix :: "complex ^ 3 ^ 3" where
  "rotated_matrix = vector [vector [0, 1, 0], vector [3 / 5, 0, 4 / 5], vector [4 / 5, 0, - 3 / 5]]"

theorem two_powers_are_not_enough:
  "\<exists>(A :: bool \<Rightarrow> complex ^ 3 ^ 3) (B :: bool \<Rightarrow> complex ^ 3 ^ 3). channel A \<and> channel B \<and> power_system A 1 = power_system B 1 \<and> power_system A 2 = power_system B 2 \<and>
    (\<forall>k\<ge>3. power_system A k \<noteq> power_system B k)"
proof -
  let ?x = "axis 1 1 :: complex ^ 3"
  have x: "cinner ?x ?x = 1" by (simp add: cinner_def sum_3 axis_def)
  have V: "adj swap_matrix ** swap_matrix = mat 1" "adj rotated_matrix ** rotated_matrix = mat 1"
    by (simp_all add: vec_eq_iff forall_3 matrix_matrix_mult_def adj_def sum_3 swap_matrix_def rotated_matrix_def mat_def)
  have y: "adj swap_matrix *v ?x = axis 2 1" "adj rotated_matrix *v ?x = axis 2 1"
    by (simp_all add: vec_eq_iff forall_3 matrix_vector_mult_def adj_def sum_3 swap_matrix_def rotated_matrix_def axis_def)
  have z: "adj swap_matrix *v axis 2 1 = 1 *s ?x" "adj rotated_matrix *v axis 2 1 = vector [3 / 5, 0, 4 / 5]"
    by (simp_all add: vec_eq_iff forall_3 matrix_vector_mult_def adj_def sum_3 swap_matrix_def rotated_matrix_def axis_def)
  have o: "cinner (axis 2 1) ?x = 0" by (simp add: cinner_def sum_3 axis_def)
  note K = line_cut_unitary[OF V(1) x] and L = line_cut_unitary[OF V(2) x]
  let ?A = "line_cut swap_matrix ?x" and ?B = "line_cut rotated_matrix ?x"
  have 1: "power_system ?A 1 = power_system ?B 1" unfolding perp_eq_iff[OF subspace_power_system subspace_power_system, symmetric] using unitary_and_line_first[OF K] unitary_and_line_first[OF L] by blast
  have 2: "power_system ?A 2 = power_system ?B 2" unfolding perp_eq_iff[OF subspace_power_system subspace_power_system, symmetric] using unitary_and_line_second[OF K refl] unitary_and_line_second[OF L refl] unfolding y by blast
  have a: "mspace.dim (power_system ?A k) = 3" if "2 \<le> k" for k
    by (rule two_dimensional_table(2)[OF K refl refl _ _ that]) (use o z(1) in \<open>auto simp only: y\<close>)
  have b: "cinner ?x (vector [3 / 5, 0, 4 / 5]) \<noteq> 0" "\<not> (\<exists>c. vector [3 / 5, 0, 4 / 5] = c *s ?x)"
    by (simp_all add: cinner_def sum_3 axis_def vec_eq_iff forall_3)
  have B3: "mspace.dim (power_system ?B 3) = 5"
    using two_dimensional_table(3)[OF L refl refl, unfolded y z(2), OF o b] by blast
  have "power_system ?A k \<noteq> power_system ?B k" if k: "3 \<le> k" for k
  proof
    assume e: "power_system ?A k = power_system ?B k"
    have "mspace.dim (power_system ?B 3) \<le> mspace.dim (power_system ?B k)"
      by (rule mspace.dim_subset[OF power_system_mono[OF unitary_and_lineD(1)[OF L] k]])
    thus False using a[of k] k B3 unfolding e[symmetric] by simp
  qed
  thus ?thesis using 1 2 unitary_and_lineD(1)[OF K] unitary_and_lineD(1)[OF L] by blast
qed

end
