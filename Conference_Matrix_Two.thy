theory Conference_Matrix_Two
  imports Pauli_Orbits Simplex_Decompositions
begin

section \<open>The matrix $H$ of the solution in dimension two at $t=-1/2$\<close>

text \<open>The entries of $H_{jk}=2\,\mathrm{Tr}(R_jR_k)$ with $j\ne k$ are cube roots of unity.\<close>

definition orbit_two :: "complex \<Rightarrow> complex \<Rightarrow> 2 \<times> 2 \<Rightarrow> complex ^ 2" where
  "orbit_two u v k = (\<chi> i. (if snd k = 1 \<and> i = 1 then - 1 else 1) * (if i = fst k then u else v))"

theorem cube_roots_conference_matrix_two:
  defines "x \<equiv> orbit_two (- 1 + \<i>) (of_real (sqrt 3) - 1)" and "y \<equiv> orbit_two (1 - \<i>) (of_real (sqrt 3) + 1)"
  defines "R \<equiv> \<lambda>k. (1 / sqrt 32) *\<^sub>R outer (x k) (y k)"
  shows "depolarizing_map (- 1 / 2) X = (\<Sum>k\<in>UNIV. R k ** X ** adj (R k))"
    and "2 * trace (R k ** R k) = 0" and "j \<noteq> k \<Longrightarrow> (2 * trace (R j ** R k)) ^ 3 = 1"
proof -
  define h where "h = complex_of_real (sqrt 3)"
  have h: "h * h = 3" "cnj h = h" unfolding h_def by (simp_all flip: of_real_mult)
  have h2: "h * (h * z) = 3 * z" for z using h(1) by (metis mult.assoc)
  have U: "(UNIV :: (2 \<times> 2) set) = {(1, 1), (1, 2), (2, 1), (2, 2)}"
  proof -
    have "(UNIV :: (2 \<times> 2) set) = UNIV \<times> UNIV" by (rule UNIV_Times_UNIV[symmetric])
    also have "\<dots> = {(1, 1), (1, 2), (2, 1), (2, 2)}" unfolding UNIV_2 by blast
    finally show ?thesis .
  qed
  have R: "R k $ a $ b * cnj (R k $ c $ e) = 1 / 32 * (x k $ a * cnj (y k $ b) * (cnj (x k $ c) * y k $ e))" for k a b c e
  proof -
    have "complex_of_real (1 / sqrt 32) * of_real (1 / sqrt 32) = 1 / 32" unfolding of_real_mult[symmetric] by (simp del: of_real_mult)
    thus ?thesis unfolding R_def outer_def by (simp add: scaleR_conv_of_real[where 'a = complex] mult_ac)
  qed
  have n: "((1 :: 2) = 2) = False" "((2 :: 2) = 1) = False" by simp_all
  have sums: "(\<Sum>m\<in>{(1, 1), (1, 2), (2, 1), (2, 2)}. g m) = g (1, 1) + (g (1, 2) + (g (2, 1) + g (2, 2)))" for g :: "2 \<times> 2 \<Rightarrow> complex" by simp
  have X: "x (1, 1) $ 1 = 1 - \<i>" "x (1, 1) $ 2 = h - 1" "x (1, 2) $ 1 = - 1 + \<i>" "x (1, 2) $ 2 = h - 1" "x (2, 1) $ 1 = 1 - h" "x (2, 1) $ 2 = - 1 + \<i>" "x (2, 2) $ 1 = h - 1" "x (2, 2) $ 2 = - 1 + \<i>"
    unfolding x_def orbit_two_def h_def by simp_all
  have Y: "y (1, 1) $ 1 = - 1 + \<i>" "y (1, 1) $ 2 = h + 1" "y (1, 2) $ 1 = 1 - \<i>" "y (1, 2) $ 2 = h + 1" "y (2, 1) $ 1 = - h - 1" "y (2, 1) $ 2 = 1 - \<i>" "y (2, 2) $ 1 = h + 1" "y (2, 2) $ 2 = 1 - \<i>"
    unfolding y_def orbit_two_def h_def by simp_all
  show "depolarizing_map (- 1 / 2) X = (\<Sum>k\<in>UNIV. R k ** X ** adj (R k))"
  proof (rule depolarizing_from_entries)
    fix i j k l :: 2
    show "(\<Sum>m\<in>UNIV. R m $ i $ j * cnj (R m $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real (- 1 / 2) * (if i = j \<and> k = l then 1 else 0)"
      unfolding R U sums
      using exhaust_2[of i] exhaust_2[of j] exhaust_2[of k] exhaust_2[of l]
      by (elim disjE; simp only: X Y) (simp_all add: h h2 algebra_simps)
  qed
  have T: "2 * trace (R j ** R k) = 1 / 16 * (cinner (y j) (x k) * cinner (y k) (x j))" for j k
  proof -
    have c: "complex_of_real (1 / sqrt 32) * of_real (1 / sqrt 32) = 1 / 32" unfolding of_real_mult[symmetric] by (simp del: of_real_mult)
    have "R j ** R k = (1 / 32) *\<^sub>R (outer (x j) (y j) ** outer (x k) (y k))"
      unfolding R_def by (simp add: vec_eq_iff matrix_matrix_mult_def sum_2 scaleR_conv_of_real[where 'a = complex] algebra_simps flip: of_real_mult)
    moreover have "trace (c *\<^sub>R M) = of_real c * trace M" for c and M :: "complex ^ 2 ^ 2" by (simp add: trace_def sum_2 scaleR_conv_of_real[where 'a = complex] algebra_simps)
    ultimately show ?thesis by (simp only: trace_outer_outer) simp
  qed
  have k: "k \<in> {(1, 1), (1, 2), (2, 1), (2, 2)}" for k :: "2 \<times> 2" using U by blast
  have I: "cinner (y j) (x k) = cnj (y j $ 1) * x k $ 1 + cnj (y j $ 2) * x k $ 2" for j k by (simp add: cinner_def sum_2)
  show "2 * trace (R k ** R k) = 0" unfolding T I
    using k[of k] by (elim insertE emptyE; simp only: X Y) (simp_all add: h h2 algebra_simps)
  show "j \<noteq> k \<Longrightarrow> (2 * trace (R j ** R k)) ^ 3 = 1" unfolding T I
    using k[of k] k[of j] by (elim insertE emptyE; simp only: X Y) (simp_all add: h h2 power3_eq_cube algebra_simps)
qed

end
