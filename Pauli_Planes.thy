theory Pauli_Planes
  imports Isometries_Of_Minors Pauli_Orbits
begin

section \<open>Orbits of an isometry under the Pauli matrices\<close>

text \<open>The index set of $\mathbb C^4$ is the group $\mathbb Z_2^2$ with $1=(0,0)$, $2=(0,1)$,
$3=(1,0)$, and $4=(1,1)$.\<close>

definition add4 :: "4 \<Rightarrow> 4 \<Rightarrow> 4" where
  "add4 i a = (if a = 1 then i else if i = 1 then a else if i = a then 1 else if i \<noteq> 2 \<and> a \<noteq> 2 then 2 else if i \<noteq> 3 \<and> a \<noteq> 3 then 3 else 4)"

definition sign4 :: "4 \<Rightarrow> 4 \<Rightarrow> real" where
  "sign4 b i = (if b = 1 \<or> i = 1 then 1 else if b = 4 \<and> i = 4 then 1 else if b = 2 \<and> i = 3 \<or> b = 3 \<and> i = 2 then 1 else - 1)"

lemma add4_table [simp]:
  "add4 1 1 = 1" "add4 1 2 = 2" "add4 1 3 = 3" "add4 1 4 = 4" "add4 2 1 = 2" "add4 2 2 = 1" "add4 2 3 = 4" "add4 2 4 = 3"
  "add4 3 1 = 3" "add4 3 2 = 4" "add4 3 3 = 1" "add4 3 4 = 2" "add4 4 1 = 4" "add4 4 2 = 3" "add4 4 3 = 2" "add4 4 4 = 1"
  by (simp_all add: add4_def)

lemma sign4_table [simp]:
  "sign4 1 1 = 1" "sign4 1 2 = 1" "sign4 1 3 = 1" "sign4 1 4 = 1" "sign4 2 1 = 1" "sign4 2 2 = - 1" "sign4 2 3 = 1" "sign4 2 4 = - 1"
  "sign4 3 1 = 1" "sign4 3 2 = 1" "sign4 3 3 = - 1" "sign4 3 4 = - 1" "sign4 4 1 = 1" "sign4 4 2 = - 1" "sign4 4 3 = - 1" "sign4 4 4 = 1"
  by (simp_all add: sign4_def)

lemma binary_group_4: "binary_group add4 1 sign4"
  unfolding binary_group_def
proof (intro conjI)
  show "\<forall>u v. add4 u v = add4 v u" by (simp add: forall_4)
  show "\<forall>u v w. add4 (add4 u v) w = add4 u (add4 v w)" by (simp add: forall_4)
  show "\<forall>u. add4 u 1 = u" by (simp add: forall_4)
  show "\<forall>u. add4 u u = 1" by (simp add: forall_4)
  show "\<forall>b u v. sign4 b (add4 u v) = sign4 b u * sign4 b v" by (simp add: forall_4)
  show "\<forall>b u. sign4 b u = sign4 u b" by (simp add: forall_4)
  show "\<forall>b u. sign4 b u = 1 \<or> sign4 b u = - 1" by (simp add: forall_4)
  have "sign4 2 2 = - 1" "sign4 3 3 = - 1" "sign4 2 4 = - 1" by simp_all
  thus "\<forall>u. u \<noteq> 1 \<longrightarrow> (\<exists>b. sign4 b u = - 1)" unfolding forall_4 by blast
qed

text \<open>The matrix \<open>pauli_plane V (a, b)\<close> is the product of a Pauli matrix and $V$, up to a phase.\<close>

definition pauli_plane :: "complex ^ 2 ^ 4 \<Rightarrow> 4 \<times> 4 \<Rightarrow> complex ^ 2 ^ 4" where
  "pauli_plane V k = (\<chi> i \<beta>. of_real (sign4 (snd k) i) * V $ add4 i (fst k) $ \<beta>)"

lemma pauli_plane_entry: "pauli_plane V k $ i $ \<beta> = of_real (sign4 (snd k) i) * V $ add4 i (fst k) $ \<beta>"
  by (simp add: pauli_plane_def)

lemmas G4 = binary_groupD[OF binary_group_4]

lemma minor2_swap: "minor2 V 2 1 = - minor2 V 1 2" "minor2 V 3 1 = - minor2 V 1 3" "minor2 V 4 1 = - minor2 V 1 4"
  "minor2 V 3 2 = - minor2 V 2 3" "minor2 V 4 2 = - minor2 V 2 4" "minor2 V 4 3 = - minor2 V 3 4" for V :: "complex ^ 2 ^ 4"
  by (simp_all add: minor2_def)

lemma minor_moduli:
  fixes V :: "complex ^ 2 ^ 4"
  assumes M: "\<And>j. (cmod (wedge V $ j))\<^sup>2 = 1 / 6"
  shows "minor2 V 1 2 * cnj (minor2 V 1 2) + minor2 V 3 4 * cnj (minor2 V 3 4) = 1 / 3" "minor2 V 1 2 * cnj (minor2 V 3 4) + minor2 V 3 4 * cnj (minor2 V 1 2) = 0"
    "minor2 V 1 3 * cnj (minor2 V 1 3) + minor2 V 2 4 * cnj (minor2 V 2 4) = 1 / 3" "minor2 V 1 3 * cnj (minor2 V 2 4) + minor2 V 2 4 * cnj (minor2 V 1 3) = 0"
    "minor2 V 1 4 * cnj (minor2 V 1 4) + minor2 V 2 3 * cnj (minor2 V 2 3) = 1 / 3" "minor2 V 1 4 * cnj (minor2 V 2 3) + minor2 V 2 3 * cnj (minor2 V 1 4) = 0"
proof -
  have e: "w * cnj w = 1 / 6" if "w = wedge V $ j" for w j
  proof -
    have "wedge V $ j * cnj (wedge V $ j) = of_real ((cmod (wedge V $ j))\<^sup>2)" by (rule complex_norm_square[symmetric])
    thus ?thesis unfolding that M by simp
  qed
  have q: "q2 * x * cnj (q2 * x) = 1 / 2 * (x * cnj x)" "(- \<i> * q2 * x) * cnj (- \<i> * q2 * x) = 1 / 2 * (x * cnj x)" for x
  proof -
    have "q2 * x * cnj (q2 * x) = (q2 * q2) * (x * cnj x)" "(- \<i> * q2 * x) * cnj (- \<i> * q2 * x) = (- \<i> * \<i>) * ((q2 * q2) * (x * cnj x))"
      unfolding complex_cnj_mult complex_cnj_minus complex_cnj_i q2(2) by (simp_all only: mult_ac minus_minus mult_minus_left mult_minus_right)
    thus "q2 * x * cnj (q2 * x) = 1 / 2 * (x * cnj x)" "(- \<i> * q2 * x) * cnj (- \<i> * q2 * x) = 1 / 2 * (x * cnj x)" unfolding q2(1) by simp_all
  qed
  have E: "a * cnj a + b * cnj b = 1 / 3" "a * cnj b + b * cnj a = 0"
    if "1 / 2 * ((a + b) * cnj (a + b)) = 1 / 6" "1 / 2 * ((a - b) * cnj (a - b)) = 1 / 6" for a b
    using that unfolding complex_cnj_add complex_cnj_diff by algebra+
  note w = wedge_entries[symmetric, THEN e, unfolded q]
  show "minor2 V 1 2 * cnj (minor2 V 1 2) + minor2 V 3 4 * cnj (minor2 V 3 4) = 1 / 3" "minor2 V 1 2 * cnj (minor2 V 3 4) + minor2 V 3 4 * cnj (minor2 V 1 2) = 0"
    using E[OF w(1,2)] .
  show "minor2 V 1 3 * cnj (minor2 V 1 3) + minor2 V 2 4 * cnj (minor2 V 2 4) = 1 / 3" "minor2 V 1 3 * cnj (minor2 V 2 4) + minor2 V 2 4 * cnj (minor2 V 1 3) = 0"
    using E[OF w(4,3)] .
  show "minor2 V 1 4 * cnj (minor2 V 1 4) + minor2 V 2 3 * cnj (minor2 V 2 3) = 1 / 3" "minor2 V 1 4 * cnj (minor2 V 2 3) + minor2 V 2 3 * cnj (minor2 V 1 4) = 0"
    using E[OF w(5,6)] .
qed

lemma minor_moduli_solved:
  fixes V :: "complex ^ 2 ^ 4"
  assumes M: "\<And>j. (cmod (wedge V $ j))\<^sup>2 = 1 / 6"
  shows "minor2 V 1 2 * cnj (minor2 V 1 2) = 1 / 3 - minor2 V 3 4 * cnj (minor2 V 3 4)" "minor2 V 1 2 * cnj (minor2 V 3 4) = - (minor2 V 3 4 * cnj (minor2 V 1 2))"
    "minor2 V 1 3 * cnj (minor2 V 1 3) = 1 / 3 - minor2 V 2 4 * cnj (minor2 V 2 4)" "minor2 V 1 3 * cnj (minor2 V 2 4) = - (minor2 V 2 4 * cnj (minor2 V 1 3))"
    "minor2 V 1 4 * cnj (minor2 V 1 4) = 1 / 3 - minor2 V 2 3 * cnj (minor2 V 2 3)" "minor2 V 1 4 * cnj (minor2 V 2 3) = - (minor2 V 2 3 * cnj (minor2 V 1 4))"
  using minor_moduli[OF M] by (simp_all add: eq_diff_eq eq_neg_iff_add_eq_0)

subsection \<open>The condition (F1)\<close>

lemma det2_adj_mult: "det2 (adj V ** W) = cnj (minor2 V 1 2) * minor2 W 1 2 + cnj (minor2 V 3 4) * minor2 W 3 4 + cnj (minor2 V 1 3) * minor2 W 1 3
      + cnj (minor2 V 2 4) * minor2 W 2 4 + cnj (minor2 V 1 4) * minor2 W 1 4 + cnj (minor2 V 2 3) * minor2 W 2 3" for V W :: "complex ^ 2 ^ 4"
  unfolding det2_def matrix_matrix_mult_def adj_def vec_lambda_beta sum_4 minor2_def complex_cnj_diff complex_cnj_mult by algebra

lemma minor2_pauli_plane: "minor2 (pauli_plane V k) p q = of_real (sign4 (snd k) p * sign4 (snd k) q) * minor2 V (add4 p (fst k)) (add4 q (fst k))"
  by (simp add: minor2_def pauli_plane_entry algebra_simps)

lemma det2_pauli_plane:
  fixes V :: "complex ^ 2 ^ 4"
  assumes M: "\<And>j. (cmod (wedge V $ j))\<^sup>2 = 1 / 6" and k: "(a, b) \<noteq> (1, 1)"
  shows "det2 (adj V ** pauli_plane V (a, b)) = - of_real (sign4 b a) / 3"
proof -
  note E' = minor_moduli_solved[OF M]
  have "(a = 1 \<or> a = 2 \<or> a = 3 \<or> a = 4) \<and> (b = 1 \<or> b = 2 \<or> b = 3 \<or> b = 4)" using exhaust_4[of a] exhaust_4[of b] by blast
  thus ?thesis using k unfolding det2_adj_mult minor2_pauli_plane fst_conv snd_conv mult.commute[of "cnj _"]
    by (elim conjE disjE) (simp_all add: minor2_swap E')
qed

lemma hermitian_pauli_form:
  fixes Z :: "complex ^ 2 ^ 2"
  assumes H: "\<And>\<alpha> \<beta>. cnj (Z $ \<beta> $ \<alpha>) = Z $ \<alpha> $ \<beta>" and D: "det2 Z = - 1 / 3"
  shows "\<exists>s a b c. a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / 3 + s\<^sup>2 \<and> Z = pauli_form s a b c"
proof -
  define s c a b where "s = (Re (Z $ 1 $ 1) + Re (Z $ 2 $ 2)) / 2" and "c = (Re (Z $ 1 $ 1) - Re (Z $ 2 $ 2)) / 2"
    and "a = Re (Z $ 2 $ 1)" and "b = Im (Z $ 2 $ 1)"
  have i: "Im (Z $ 1 $ 1) = 0" "Im (Z $ 2 $ 2) = 0" "Re (Z $ 1 $ 2) = Re (Z $ 2 $ 1)" "Im (Z $ 1 $ 2) = - Im (Z $ 2 $ 1)"
    using H[of 1 1] H[of 2 2] H[of 2 1] by (auto simp: complex_eq_iff)
  have Z: "Z = pauli_form s a b c" unfolding matrix_eq_2 pauli_form_entries by (simp add: complex_eq_iff i s_def a_def b_def c_def field_simps)
  have "Re (det2 Z) = (s + c) * (s - c) - (a * a + b * b)" unfolding Z det2_def pauli_form_entries by simp
  hence "a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / 3 + s\<^sup>2" unfolding D by (simp add: power2_eq_square algebra_simps)
  thus ?thesis using Z by blast
qed

theorem pauli_plane_products:
  fixes V :: "complex ^ 2 ^ 4"
  assumes M: "\<And>j. (cmod (wedge V $ j))\<^sup>2 = 1 / 6" and jk: "j \<noteq> k"
  shows "\<exists>e s a b c. cmod e = 1 \<and> a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / 3 + s\<^sup>2 \<and>
    (\<forall>\<alpha> \<beta>. (adj (pauli_plane V j) ** pauli_plane V k) $ \<alpha> $ \<beta> = e * pauli_form s a b c $ \<alpha> $ \<beta>)"
proof -
  define a b where "a = add4 (fst j) (fst k)" and "b = add4 (snd j) (snd k)"
  have z: "add4 u v = 1 \<longleftrightarrow> u = v" for u v using G4(1-4) by metis
  have ab: "(a, b) \<noteq> (1, 1)" using jk unfolding a_def b_def by (simp add: z prod_eq_iff)
  define W where "W = adj V ** pauli_plane V (a, b)"
  have W: "W $ \<alpha> $ \<beta> = (\<Sum>u\<in>UNIV. of_real (sign4 b u) * (cnj (V $ u $ \<alpha>) * V $ add4 u a $ \<beta>))" for \<alpha> \<beta>
    unfolding W_def product_entry pauli_plane_entry by (simp add: mult_ac)
  have h: "cnj (W $ \<beta> $ \<alpha>) = of_real (sign4 b a) * W $ \<alpha> $ \<beta>" for \<alpha> \<beta>
  proof -
    have "cnj (W $ \<beta> $ \<alpha>) = (\<Sum>u\<in>UNIV. of_real (sign4 b u) * (V $ u $ \<beta> * cnj (V $ add4 u a $ \<alpha>)))" unfolding W cnj_sum by simp
    also have "\<dots> = (\<Sum>u\<in>UNIV. of_real (sign4 b (add4 u a)) * (V $ add4 u a $ \<beta> * cnj (V $ add4 (add4 u a) a $ \<alpha>)))"
      by (rule shift_sum[OF binary_group_4, symmetric])
    also have "\<dots> = of_real (sign4 b a) * W $ \<alpha> $ \<beta>" unfolding W sum_distrib_left
      by (rule sum.cong[OF refl]) (simp only: G4(2,3,4,5) of_real_mult mult_ac)
    finally show ?thesis .
  qed
  have P: "(adj (pauli_plane V j) ** pauli_plane V k) $ \<alpha> $ \<beta> = of_real (sign4 b (fst j)) * W $ \<alpha> $ \<beta>" for \<alpha> \<beta>
  proof -
    have "(adj (pauli_plane V j) ** pauli_plane V k) $ \<alpha> $ \<beta> = (\<Sum>u\<in>UNIV. of_real (sign4 b u) * (cnj (V $ add4 u (fst j) $ \<alpha>) * V $ add4 u (fst k) $ \<beta>))"
      unfolding product_entry pauli_plane_entry b_def
      by (rule sum.cong[OF refl]) (simp add: G4(5) G4(6)[of "add4 _ _"] G4(6)[of _ "snd j"] G4(6)[of _ "snd k"] mult_ac)
    also have "\<dots> = (\<Sum>u\<in>UNIV. of_real (sign4 b (add4 u (fst j))) * (cnj (V $ add4 (add4 u (fst j)) (fst j) $ \<alpha>) * V $ add4 (add4 u (fst j)) (fst k) $ \<beta>))"
      by (rule shift_sum[OF binary_group_4, symmetric])
    also have "\<dots> = of_real (sign4 b (fst j)) * W $ \<alpha> $ \<beta>" unfolding W sum_distrib_left a_def
      by (rule sum.cong[OF refl]) (simp only: G4(2,3,4,5) of_real_mult mult_ac)
    finally show ?thesis .
  qed
  have c1: "cmod (of_real (sign4 b (fst j))) = 1" using G4(7)[of b "fst j"] by auto
  show ?thesis
  proof (cases "sign4 b a = 1")
    case True
    have "det2 W = - 1 / 3" unfolding W_def det2_pauli_plane[OF M ab] True by simp
    moreover have "cnj (W $ \<beta> $ \<alpha>) = W $ \<alpha> $ \<beta>" for \<alpha> \<beta> unfolding h True by simp
    ultimately obtain s a' b' c where F: "a'\<^sup>2 + b'\<^sup>2 + c\<^sup>2 = 1 / 3 + s\<^sup>2" "W = pauli_form s a' b' c" using hermitian_pauli_form by blast
    show ?thesis by (intro exI[of _ "of_real (sign4 b (fst j))"] exI[of _ s] exI[of _ a'] exI[of _ b'] exI[of _ c] conjI allI) (rule c1, rule F(1), simp only: P F(2)[symmetric])
  next
    case False
    hence m: "sign4 b a = - 1" using G4(7) by blast
    define Z where "Z = (\<chi> \<alpha> \<beta>. \<i> * W $ \<alpha> $ \<beta>)"
    have "det2 Z = - det2 W" unfolding Z_def det2_def by (simp add: algebra_simps)
    hence "det2 Z = - 1 / 3" unfolding W_def det2_pauli_plane[OF M ab] m by simp
    moreover have "cnj (Z $ \<beta> $ \<alpha>) = Z $ \<alpha> $ \<beta>" for \<alpha> \<beta> unfolding Z_def by (simp add: h m)
    ultimately obtain s a' b' c where F: "a'\<^sup>2 + b'\<^sup>2 + c\<^sup>2 = 1 / 3 + s\<^sup>2" "Z = pauli_form s a' b' c" using hermitian_pauli_form by blast
    have W': "W $ \<alpha> $ \<beta> = - \<i> * pauli_form s a' b' c $ \<alpha> $ \<beta>" for \<alpha> \<beta> unfolding F(2)[symmetric] Z_def by simp
    have "cmod (- \<i> * of_real (sign4 b (fst j))) = 1" using c1 by (simp add: norm_mult)
    thus ?thesis
      by (intro exI[of _ "- \<i> * of_real (sign4 b (fst j))"] exI[of _ s] exI[of _ a'] exI[of _ b'] exI[of _ c] conjI allI) (assumption, rule F(1), simp only: P W' mult_ac)
  qed
qed

subsection \<open>The conditions (F3)--(F5)\<close>

lemma isometry_entry:
  fixes V :: "complex ^ 2 ^ 4"
  assumes "adj V ** V = mat 1"
  shows "(\<Sum>p\<in>UNIV. V $ p $ \<beta> * cnj (V $ p $ \<beta>')) = (if \<beta> = \<beta>' then 1 else 0)"
proof -
  have "(adj V ** V) $ \<beta>' $ \<beta> = (if \<beta>' = \<beta> then 1 else 0)" unfolding assms by (simp add: mat_def)
  thus ?thesis unfolding adj_def matrix_matrix_mult_def by (simp add: mult.commute eq_commute)
qed

lemma add4_cancel: "add4 i (add4 i j) = j" "add4 (add4 i j) j = i" "(add4 i j = 1) = (i = j)"
proof -
  show 1: "add4 i (add4 i j) = j" using G4(2)[of i i j] G4(4)[of i] G4(1)[of 1 j] G4(3)[of j] by simp
  show "add4 (add4 i j) j = i" using G4(2)[of i j j] G4(4)[of j] G4(3)[of i] by simp
  show "(add4 i j = 1) = (i = j)" using 1 G4(3)[of i] G4(4)[of i] by metis
qed

text \<open>The products of the minors $m_d(u)=m(u,u+d)$.\<close>

lemma minor_products:
  fixes V :: "complex ^ 2 ^ 4"
  assumes M: "\<And>j. (cmod (wedge V $ j))\<^sup>2 = 1 / 6" and d: "d \<noteq> 1"
  defines "m \<equiv> \<lambda>u. minor2 V u (add4 u d)"
  shows "(\<Sum>u\<in>UNIV. m u * cnj (m (add4 u r))) = 2 / 3 * ((if r = 1 then 1 else 0) - (if r = d then 1 else 0))"
proof -
  note s = minor2_swap[of V] and E = minor_moduli_solved[OF M]
  have d: "d = 2 \<or> d = 3 \<or> d = 4" and r: "r = 1 \<or> r = 2 \<or> r = 3 \<or> r = 4" using exhaust_4[of d] exhaust_4[of r] d by auto
  from d show ?thesis
  proof (elim disjE)
    assume d: "d = 2"
    from r show ?thesis unfolding m_def sum_4 d by (elim disjE) (simp_all add: s E)
  next
    assume d: "d = 3"
    from r show ?thesis unfolding m_def sum_4 d by (elim disjE) (simp_all add: s E)
  next
    assume d: "d = 4"
    from r show ?thesis unfolding m_def sum_4 d by (elim disjE) (simp_all add: s E)
  qed
qed

theorem pauli_plane_frame:
  fixes V :: "complex ^ 2 ^ 4"
  assumes V: "adj V ** V = mat 1" and M: "\<And>j. (cmod (wedge V $ j))\<^sup>2 = 1 / 6"
  shows "plane_frame (pauli_plane V)"
proof -
  have sg: "complex_of_real (sign4 b i) * of_real (sign4 b i) = 1" for b i using G4(7)[of b i] by auto
  have ch: "(\<Sum>b\<in>UNIV. complex_of_real (sign4 b u)) = (if u = 1 then 4 else 0)" for u
    using arg_cong[OF character_sum[OF binary_group_4, of u], of complex_of_real] by (simp split: if_splits)
  have sh: "(\<Sum>a\<in>UNIV. F (add4 i a)) = (\<Sum>u\<in>UNIV. F u)" for F :: "4 \<Rightarrow> complex" and i
    using shift_sum[OF binary_group_4, of F i] by (simp add: G4(1)[of _ i])
  have pr: "(\<Sum>k\<in>UNIV. f (fst k) * g (snd k)) = (\<Sum>a\<in>UNIV. f a) * (\<Sum>b\<in>UNIV. g b)" for f g :: "4 \<Rightarrow> complex"
    unfolding sum_product UNIV_Times_UNIV[symmetric] sum.cartesian_product by (simp add: case_prod_unfold)
  have two: "(\<Sum>k\<in>UNIV. pauli_plane V k $ i $ \<beta> * cnj (pauli_plane V k $ i' $ \<beta>')) = (if i = i' \<and> \<beta> = \<beta>' then of_nat CARD(4) else 0)" for i i' \<beta> \<beta>'
  proof -
    have "(\<Sum>k\<in>UNIV. pauli_plane V k $ i $ \<beta> * cnj (pauli_plane V k $ i' $ \<beta>'))
        = (\<Sum>k\<in>UNIV. (V $ add4 i (fst k) $ \<beta> * cnj (V $ add4 i' (fst k) $ \<beta>')) * of_real (sign4 (snd k) (add4 i i')))"
      unfolding pauli_plane_entry G4(5) by (rule sum.cong[OF refl]) (simp add: mult_ac)
    also have "\<dots> = (\<Sum>a\<in>UNIV. V $ add4 i a $ \<beta> * cnj (V $ add4 i' a $ \<beta>')) * (if i = i' then 4 else 0)"
      unfolding pr[of "\<lambda>a. V $ add4 i a $ \<beta> * cnj (V $ add4 i' a $ \<beta>')" "\<lambda>b. of_real (sign4 b (add4 i i'))"] ch add4_cancel(3) ..
    finally show ?thesis using sh[of "\<lambda>u. V $ u $ \<beta> * cnj (V $ u $ \<beta>')" i] isometry_entry[OF V, of \<beta> \<beta>'] by auto
  qed
  have iso: "adj (pauli_plane V k) ** pauli_plane V k = mat 1" for k
  proof -
    have "(adj (pauli_plane V k) ** pauli_plane V k) $ \<alpha> $ \<beta> = mat 1 $ \<alpha> $ \<beta>" for \<alpha> \<beta>
    proof -
      have "(adj (pauli_plane V k) ** pauli_plane V k) $ \<alpha> $ \<beta> = (\<Sum>i\<in>UNIV. (\<lambda>u. V $ u $ \<beta> * cnj (V $ u $ \<alpha>)) (add4 i (fst k)))"
        unfolding product_entry pauli_plane_entry
      proof (rule sum.cong[OF refl])
        fix i
        have "cnj (of_real (sign4 (snd k) i) * V $ add4 i (fst k) $ \<alpha>) * (of_real (sign4 (snd k) i) * V $ add4 i (fst k) $ \<beta>)
            = (of_real (sign4 (snd k) i) * of_real (sign4 (snd k) i)) * (V $ add4 i (fst k) $ \<beta> * cnj (V $ add4 i (fst k) $ \<alpha>))" by simp
        thus "cnj (of_real (sign4 (snd k) i) * V $ add4 i (fst k) $ \<alpha>) * (of_real (sign4 (snd k) i) * V $ add4 i (fst k) $ \<beta>)
            = V $ add4 i (fst k) $ \<beta> * cnj (V $ add4 i (fst k) $ \<alpha>)" unfolding sg by simp
      qed
      also have "\<dots> = (\<Sum>u\<in>UNIV. V $ u $ \<beta> * cnj (V $ u $ \<alpha>))" by (rule shift_sum[OF binary_group_4])
      finally show ?thesis unfolding isometry_entry[OF V] by (simp add: mat_def eq_commute)
    qed
    thus ?thesis by (simp add: vec_eq_iff)
  qed
  have four: "(\<Sum>k\<in>UNIV. pauli_plane V k $ i $ \<beta> * pauli_plane V k $ j $ \<beta>' * cnj (minor2 (pauli_plane V k) p q))
      = sgn2 \<beta> \<beta>' * of_real (real CARD(4) / (real CARD(4) - 1)) * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0))" for i j p q \<beta> \<beta>'
  proof -
    define d r where "d = add4 i j" and "r = add4 i p"
    define F where "F a = V $ add4 i a $ \<beta> * V $ add4 j a $ \<beta>' * cnj (minor2 V (add4 p a) (add4 q a))" for a
    have "(\<Sum>k\<in>UNIV. pauli_plane V k $ i $ \<beta> * pauli_plane V k $ j $ \<beta>' * cnj (minor2 (pauli_plane V k) p q))
        = (\<Sum>k\<in>UNIV. F (fst k) * of_real (sign4 (snd k) (add4 d (add4 p q))))"
      unfolding pauli_plane_entry minor2_def G4(5) d_def F_def by (rule sum.cong[OF refl]) (simp add: algebra_simps)
    also have "\<dots> = (\<Sum>a\<in>UNIV. F a) * (if d = add4 p q then 4 else 0)"
      unfolding pr[of F "\<lambda>b. of_real (sign4 b (add4 d (add4 p q)))"] ch add4_cancel(3) ..
    finally have L: "(\<Sum>k\<in>UNIV. pauli_plane V k $ i $ \<beta> * pauli_plane V k $ j $ \<beta>' * cnj (minor2 (pauli_plane V k) p q)) = (\<Sum>a\<in>UNIV. F a) * (if d = add4 p q then 4 else 0)" .
    have pj: "p = j \<longleftrightarrow> r = d" unfolding r_def d_def using add4_cancel(1) by metis
    have ip: "i = p \<longleftrightarrow> r = 1" unfolding r_def add4_cancel(3) ..
    show ?thesis
    proof (cases "d = add4 p q")
      case False
      have "\<not> (i = p \<and> j = q)" using False unfolding d_def by blast
      moreover have "\<not> (i = q \<and> j = p)" using False unfolding d_def G4(1)[of i j] by blast
      ultimately show ?thesis unfolding L if_not_P[OF False] by (simp only: if_not_P) simp
    next
      case True
      have q: "q = add4 p d" unfolding True add4_cancel(1) ..
      have j: "j = add4 i d" unfolding d_def add4_cancel(1) ..
      have p: "p = add4 i r" unfolding r_def add4_cancel(1) ..
      show ?thesis
      proof (cases "d = 1")
        case d1: True
        hence "q = p" "j = i" unfolding q j using G4(3) by simp_all
        hence "F a = 0" for a by (simp add: F_def minor2_def)
        hence "(\<Sum>a\<in>UNIV. F a) = 0" by simp
        thus ?thesis unfolding L unfolding \<open>q = p\<close> \<open>j = i\<close> by simp
      next
        case d1: False
        define m where "m u = minor2 V u (add4 u d)" for u
        have ac: "add4 (add4 u a) b = add4 (add4 u b) a" for u a b using G4(1,2) by metis
        have F: "F a = V $ add4 i a $ \<beta> * V $ add4 (add4 i a) d $ \<beta>' * cnj (m (add4 (add4 i a) r))" for a
          unfolding F_def m_def q j p by (simp only: ac[of _ d a] ac[of _ r a])
        have "(\<Sum>a\<in>UNIV. F a) = (\<Sum>u\<in>UNIV. V $ u $ \<beta> * V $ add4 u d $ \<beta>' * cnj (m (add4 u r)))"
          unfolding F by (rule sh[of "\<lambda>u. V $ u $ \<beta> * V $ add4 u d $ \<beta>' * cnj (m (add4 u r))"])
        moreover have "(\<Sum>u\<in>UNIV. V $ u $ \<beta> * V $ add4 u d $ \<beta>' * cnj (m (add4 u r))) = (\<Sum>u\<in>UNIV. - (V $ add4 u d $ \<beta> * V $ u $ \<beta>' * cnj (m (add4 u r))))"
        proof -
          have "m (add4 u d) = - m u" for u unfolding m_def add4_cancel(2) by (simp add: minor2_def)
          hence "V $ add4 u d $ \<beta> * V $ add4 (add4 u d) d $ \<beta>' * cnj (m (add4 (add4 u d) r)) = - (V $ add4 u d $ \<beta> * V $ u $ \<beta>' * cnj (m (add4 u r)))" for u
            unfolding add4_cancel(2) ac[of u d r] by simp
          thus ?thesis using shift_sum[OF binary_group_4, of "\<lambda>u. V $ u $ \<beta> * V $ add4 u d $ \<beta>' * cnj (m (add4 u r))" d] by simp
        qed
        ultimately have "2 * (\<Sum>a\<in>UNIV. F a) = (\<Sum>u\<in>UNIV. V $ u $ \<beta> * V $ add4 u d $ \<beta>' * cnj (m (add4 u r))) + (\<Sum>u\<in>UNIV. - (V $ add4 u d $ \<beta> * V $ u $ \<beta>' * cnj (m (add4 u r))))" by simp
        also have "\<dots> = (\<Sum>u\<in>UNIV. sgn2 \<beta> \<beta>' * (m u * cnj (m (add4 u r))))"
          unfolding sum.distrib[symmetric]
        proof (rule sum.cong[OF refl])
          fix u
          have "V $ u $ \<beta> * V $ add4 u d $ \<beta>' - V $ add4 u d $ \<beta> * V $ u $ \<beta>' = sgn2 \<beta> \<beta>' * m u"
            unfolding m_def minor2_def sgn2_def using exhaust_2[of \<beta>] exhaust_2[of \<beta>'] by (elim disjE) simp_all
          thus "V $ u $ \<beta> * V $ add4 u d $ \<beta>' * cnj (m (add4 u r)) + - (V $ add4 u d $ \<beta> * V $ u $ \<beta>' * cnj (m (add4 u r))) = sgn2 \<beta> \<beta>' * (m u * cnj (m (add4 u r)))"
            by algebra
        qed
        also have "\<dots> = sgn2 \<beta> \<beta>' * (2 / 3 * ((if r = 1 then 1 else 0) - (if r = d then 1 else 0)))"
          unfolding sum_distrib_left[symmetric] m_def minor_products[OF M d1] ..
        finally have T: "2 * (\<Sum>a\<in>UNIV. F a) = sgn2 \<beta> \<beta>' * (2 / 3 * ((if r = 1 then 1 else 0) - (if r = d then 1 else 0)))" .
        have "x = v * (1 / 3 * y)" if "2 * x = v * (2 / 3 * y)" for x v y :: complex using that by algebra
        from this[OF T] have S: "(\<Sum>a\<in>UNIV. F a) = sgn2 \<beta> \<beta>' * (1 / 3 * ((if r = 1 then 1 else 0) - (if r = d then 1 else 0)))" .
        have "i = p \<and> j = q \<longleftrightarrow> r = 1" "i = q \<and> j = p \<longleftrightarrow> r = d"
          using ip pj j q add4_cancel(2) by metis+
        thus ?thesis unfolding L S using True by simp
      qed
    qed
  qed
  show ?thesis unfolding plane_frame_def using iso two four by blast
qed

text \<open>Every choice of phases $\gamma_j$ with $\sum_je^{2i\gamma_j}=0$ gives a solution of (F1) and (F3)--(F5).
The number $t$ does not occur.\<close>

theorem pauli_planes_from_phases:
  fixes \<gamma> :: "6 \<Rightarrow> real"
  assumes g: "(\<Sum>j\<in>UNIV. cis (2 * \<gamma> j)) = 0"
  shows "\<exists>V :: complex ^ 2 ^ 4. (\<forall>j. wedge V $ j = of_real (1 / sqrt 6) * cis (\<gamma> j)) \<and> plane_frame (pauli_plane V) \<and>
    (\<forall>j k. j \<noteq> k \<longrightarrow> (\<exists>e s a b c. cmod e = 1 \<and> a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / 3 + s\<^sup>2 \<and>
      (\<forall>\<alpha> \<beta>. (adj (pauli_plane V j) ** pauli_plane V k) $ \<alpha> $ \<beta> = e * pauli_form s a b c $ \<alpha> $ \<beta>)))"
proof -
  define w :: "complex ^ 6" where "w = (\<chi> j. of_real (1 / sqrt 6) * cis (\<gamma> j))"
  have w: "w $ j = of_real (1 / sqrt 6) * cis (\<gamma> j)" for j by (simp add: w_def)
  have s: "complex_of_real (1 / sqrt 6) * of_real (1 / sqrt 6) = 1 / 6" unfolding of_real_mult[symmetric] by (simp del: of_real_mult)
  have sq: "w $ j * w $ j = 1 / 6 * cis (2 * \<gamma> j)" for j
  proof -
    have "w $ j * w $ j = (of_real (1 / sqrt 6) * of_real (1 / sqrt 6)) * (cis (\<gamma> j) * cis (\<gamma> j))" unfolding w by (simp only: mult_ac)
    thus ?thesis unfolding s cis_mult by simp
  qed
  have "bilin w w = 1 / 6 * (\<Sum>j\<in>UNIV. cis (2 * \<gamma> j))" unfolding bilin_def sq sum_distrib_left ..
  hence i: "bilin w w = 0" unfolding g by simp
  have u: "cnj (w $ j) * w $ j = 1 / 6" for j
  proof -
    have "cnj (w $ j) * w $ j = (of_real (1 / sqrt 6) * of_real (1 / sqrt 6)) * (cnj (cis (\<gamma> j)) * cis (\<gamma> j))" unfolding w complex_cnj_mult complex_cnj_complex_of_real by (simp only: mult_ac)
    moreover have "cnj (cis (\<gamma> j)) * cis (\<gamma> j) = 1" by (simp add: cis_cnj cis_mult)
    ultimately show ?thesis unfolding s by simp
  qed
  have n: "cinner w w = 1" unfolding cinner_def u by simp
  have "w $ 1 \<noteq> 0" unfolding w by simp
  from isometry_of_isotropic_vector[OF i n this] obtain V :: "complex ^ 2 ^ 4" where V: "adj V ** V = mat 1" "wedge V = w" by blast
  have M: "(cmod (wedge V $ j))\<^sup>2 = 1 / 6" for j
  proof -
    have "complex_of_real ((cmod (w $ j))\<^sup>2) = w $ j * cnj (w $ j)" by (rule complex_norm_square)
    also have "\<dots> = of_real (1 / 6)" using u[of j] by (simp add: mult.commute)
    finally show ?thesis unfolding V(2) of_real_eq_iff .
  qed
  show ?thesis
    by (rule exI[of _ V], intro conjI allI impI) (simp only: V(2) w, rule pauli_plane_frame[OF V(1) M], rule pauli_plane_products[OF M], assumption)
qed

end
