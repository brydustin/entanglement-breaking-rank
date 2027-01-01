theory Seen_From_One
  imports Exterior_Square
begin

section \<open>The planes seen from one of them\<close>

text \<open>We multiply the isometries $V_l$ by phases such that $V_i^*V_l$ is Hermitian for all $l\ne i$.\<close>

lemma star_phases:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n"
  shows "\<exists>(W :: 'k \<Rightarrow> complex ^ 2 ^ 'd) e'. plane_frame W \<and> plane_data W e' s n \<and> (\<forall>l. l \<noteq> i \<longrightarrow> e' i l = 1)"
proof (intro exI conjI allI impI)
  define c where "c k = (if k = i then 1 else cnj (e i k))" for k
  have c1: "cmod (c k) = 1" for k using plane_dataD(1)[OF D, of i k] by (simp add: c_def)
  hence cc: "c k * cnj (c k) = 1" for k by (simp only: complex_norm_square[symmetric]) simp
  have I: "adj (mat 1) ** mat 1 = (mat 1 :: complex ^ 2 ^ 2)" "mat 1 ** adj (mat 1) = (mat 1 :: complex ^ 2 ^ 2)"
    by (simp_all add: adj_def mat_def vec_eq_iff matrix_matrix_mult_def sum_2 forall_2)
  let ?W = "change_basis V c (mat 1)" and ?e = "\<lambda>j k. cnj (c j) * c k * e j k"
  show "plane_frame ?W" by (rule plane_frame_change[OF F I cc])
  have W: "?W k $ a $ \<beta> = c k * V k $ a $ \<beta>" for k a \<beta>
    using exhaust_2[of \<beta>] by (elim disjE) (simp_all add: change_basis_def mat_def)
  have p: "(adj (?W j) ** ?W k) $ \<alpha> $ \<beta> = cnj (c j) * c k * (adj (V j) ** V k) $ \<alpha> $ \<beta>" for j k \<alpha> \<beta>
    unfolding product_entry W complex_cnj_mult sum_distrib_left by (rule sum.cong[OF refl]) (simp only: mult_ac)
  show "plane_data ?W ?e s n"
    unfolding plane_data_def
  proof (intro allI impI conjI)
    fix j k :: 'k assume jk: "j \<noteq> k"
    note P = plane_dataD[OF D jk]
    show "cmod (?e j k) = 1" unfolding norm_mult complex_mod_cnj c1 P(1) by simp
    show "?e k j = cnj (?e j k)" unfolding P(2) by (simp add: mult_ac)
    show "s k j = s j k" "n k j = n j k" "n j k \<bullet> n j k = 1 / 3 + (s j k)\<^sup>2 / 9" by (rule P(3-5))+
    show "(adj (?W j) ** ?W k) $ \<alpha> $ \<beta> = ?e j k * pauli_mat (s j k) (n j k) $ \<alpha> $ \<beta>" for \<alpha> \<beta>
      unfolding p P(6) by (simp only: mult.assoc)
  qed
  show "?e i l = 1" if "l \<noteq> i" for l
    using phase_square[OF D that[symmetric]] that by (simp add: c_def mult.commute)
qed

subsection \<open>Products of the vectors of minors\<close>

lemma bilin_wedge_self: "bilin (wedge V) (wedge V) = 0"
  unfolding bilin_wedge minor2_def by algebra

lemma pauli_products:
  fixes s1 s2 s3 :: real and n1 n2 n3 :: "real ^ 3" and \<psi> :: complex
  defines "Z1 \<equiv> pauli_mat s1 n1" and "Z2 \<equiv> pauli_mat s2 n2" and "Z3 \<equiv> pauli_mat s3 n3"
  assumes n1: "n1 \<bullet> n1 = 1 / 3 + s1\<^sup>2 / 9" and n2: "n2 \<bullet> n2 = 1 / 3 + s2\<^sup>2 / 9" and n3: "n3 \<bullet> n3 = 1 / 3 + s3\<^sup>2 / 9"
  shows "det2 (\<chi> a b. mat 1 $ a $ b - (Z3 ** Z3) $ a $ b) = of_real (4 / 9 * (1 - s3\<^sup>2))"
    and "det2 (\<chi> a b. mat 1 $ a $ b - (Z3 ** Z3) $ a $ b) + det2 (\<chi> a b. \<psi> * Z1 $ a $ b - (Z3 ** Z2) $ a $ b)
      + det2 (\<chi> a b. Z2 $ a $ b - \<psi> * (Z3 ** Z1) $ a $ b) = 2 / 9 * (1 - \<psi>\<^sup>2) + 4 / 9 * of_real s3 * (\<psi> * of_real (triple_m s1 s2 n1 n2) - of_real s3)"
proof -
  define x1 y1 z1 x2 y2 z2 x3 y3 z3 where "x1 = complex_of_real (n1 $ 1)" and "y1 = \<i> * complex_of_real (n1 $ 2)" and "z1 = complex_of_real (n1 $ 3)"
    and "x2 = complex_of_real (n2 $ 1)" and "y2 = \<i> * complex_of_real (n2 $ 2)" and "z2 = complex_of_real (n2 $ 3)"
    and "x3 = complex_of_real (n3 $ 1)" and "y3 = \<i> * complex_of_real (n3 $ 2)" and "z3 = complex_of_real (n3 $ 3)"
  define c1 c2 c3 where "c1 = complex_of_real s1 / 3" and "c2 = complex_of_real s2 / 3" and "c3 = complex_of_real s3 / 3"
  note xs = x1_def y1_def z1_def x2_def y2_def z2_def x3_def y3_def z3_def
  have E1: "Z1 $ 1 $ 1 = c1 + z1" "Z1 $ 2 $ 2 = c1 - z1" "Z1 $ 1 $ 2 = x1 - y1" "Z1 $ 2 $ 1 = x1 + y1"
    and E2: "Z2 $ 1 $ 1 = c2 + z2" "Z2 $ 2 $ 2 = c2 - z2" "Z2 $ 1 $ 2 = x2 - y2" "Z2 $ 2 $ 1 = x2 + y2"
    and E3: "Z3 $ 1 $ 1 = c3 + z3" "Z3 $ 2 $ 2 = c3 - z3" "Z3 $ 1 $ 2 = x3 - y3" "Z3 $ 2 $ 1 = x3 + y3"
    unfolding Z1_def Z2_def Z3_def pauli_mat_entries xs c1_def c2_def c3_def by (simp_all add: complex_eq_iff)
  have N: "3 * (x\<^sup>2 - y\<^sup>2 + z\<^sup>2) = 1 + 3 * c\<^sup>2"
    if "n \<bullet> n = 1 / 3 + s\<^sup>2 / 9" and "x = complex_of_real (n $ 1)" "y = \<i> * complex_of_real (n $ 2)" "z = complex_of_real (n $ 3)" "c = complex_of_real s / 3"
    for n :: "real ^ 3" and s x y z c
  proof -
    have "3 * ((n $ 1)\<^sup>2 + (n $ 2)\<^sup>2 + (n $ 3)\<^sup>2) = 1 + 3 * (s / 3)\<^sup>2"
      using that(1) by (simp add: inner_vec_def sum_3 power2_eq_square)
    from arg_cong[OF this, of complex_of_real] show ?thesis unfolding that(2-5) by (simp add: power_mult_distrib)
  qed
  note N1 = N[OF n1 x1_def y1_def z1_def c1_def] and N2 = N[OF n2 x2_def y2_def z2_def c2_def] and N3 = N[OF n3 x3_def y3_def z3_def c3_def]
  have m: "complex_of_real (triple_m s1 s2 n1 n2) = 3 * (x1 * x2 - y1 * y2 + z1 * z2) - 3 * c1 * c2"
    unfolding triple_m_def xs c1_def c2_def by (simp add: inner_vec_def sum_3)
  have I: "(mat 1 :: complex ^ 2 ^ 2) $ 1 $ 1 = 1" "(mat 1 :: complex ^ 2 ^ 2) $ 1 $ 2 = 0" "(mat 1 :: complex ^ 2 ^ 2) $ 2 $ 1 = 0" "(mat 1 :: complex ^ 2 ^ 2) $ 2 $ 2 = 1"
    by (simp_all add: mat_def)
  let ?A = "det2 (\<chi> a b. mat 1 $ a $ b - (Z3 ** Z3) $ a $ b)"
  have A: "9 * ?A = 4 * (1 - 9 * c3\<^sup>2)"
    unfolding det2_def vec_lambda_beta mult_entry_2 E3 I using N3 by algebra
  have s3: "complex_of_real s3 = 3 * c3" by (simp add: c3_def)
  have "9 * of_real (4 / 9 * (1 - s3\<^sup>2)) = 4 * (1 - 9 * c3\<^sup>2)" unfolding of_real_mult of_real_diff of_real_power s3 by (simp add: power_mult_distrib)
  hence "9 * ?A = 9 * of_real (4 / 9 * (1 - s3\<^sup>2))" unfolding A by (rule sym)
  thus "?A = of_real (4 / 9 * (1 - s3\<^sup>2))" by (rule mult_left_cancel[THEN iffD1, rotated]) simp
  let ?B = "det2 (\<chi> a b. \<psi> * Z1 $ a $ b - (Z3 ** Z2) $ a $ b) + det2 (\<chi> a b. Z2 $ a $ b - \<psi> * (Z3 ** Z1) $ a $ b)"
  have B: "9 * ?B = - 2 * (1 + \<psi>\<^sup>2) + 36 * c3 * \<psi> * (x1 * x2 - y1 * y2 + z1 * z2 - c1 * c2)"
  proof -
    have D: "3 * det2 Z1 = - 1" "3 * det2 Z2 = - 1" "3 * det2 Z3 = - 1"
      unfolding det2_def E1 E2 E3 using N1 N2 N3 by algebra+
    let ?T = "(Z1 $ 1 $ 1 + Z1 $ 2 $ 2) * ((Z3 ** Z2) $ 1 $ 1 + (Z3 ** Z2) $ 2 $ 2) + (Z2 $ 1 $ 1 + Z2 $ 2 $ 2) * ((Z3 ** Z1) $ 1 $ 1 + (Z3 ** Z1) $ 2 $ 2)
      - ((Z1 ** (Z3 ** Z2)) $ 1 $ 1 + (Z1 ** (Z3 ** Z2)) $ 2 $ 2) - ((Z2 ** (Z3 ** Z1)) $ 1 $ 1 + (Z2 ** (Z3 ** Z1)) $ 2 $ 2)"
    have "?B = \<psi>\<^sup>2 * det2 Z1 + det2 Z3 * det2 Z2 + det2 Z2 + \<psi>\<^sup>2 * (det2 Z3 * det2 Z1) - \<psi> * ?T"
      unfolding det2_def vec_lambda_beta mult_entry_2 by algebra
    hence b: "9 * ?B = 3 * \<psi>\<^sup>2 * (3 * det2 Z1) + (3 * det2 Z3) * (3 * det2 Z2) + 3 * (3 * det2 Z2) + \<psi>\<^sup>2 * ((3 * det2 Z3) * (3 * det2 Z1)) - 9 * \<psi> * ?T"
      by algebra
    have t: "?T = 4 * c3 * (c1 * c2 - (x1 * x2 - y1 * y2 + z1 * z2))"
      unfolding mult_entry_2 E1 E2 E3 by algebra
    show ?thesis unfolding b D t by algebra
  qed
  have "9 * (?A + ?B) = 9 * (2 / 9 * (1 - \<psi>\<^sup>2) + 4 / 9 * of_real s3 * (\<psi> * of_real (triple_m s1 s2 n1 n2) - of_real s3))"
    unfolding distrib_left[of 9 ?A] A B m s3 by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  thus "?A + det2 (\<chi> a b. \<psi> * Z1 $ a $ b - (Z3 ** Z2) $ a $ b) + det2 (\<chi> a b. Z2 $ a $ b - \<psi> * (Z3 ** Z1) $ a $ b)
      = 2 / 9 * (1 - \<psi>\<^sup>2) + 4 / 9 * of_real s3 * (\<psi> * of_real (triple_m s1 s2 n1 n2) - of_real s3)"
    unfolding add.assoc by (rule mult_left_cancel[THEN iffD1, rotated]) simp
qed

lemma star_products:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 4"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and st: "\<And>l. l \<noteq> i \<Longrightarrow> e i l = 1" and ji: "j \<noteq> i"
  defines "w \<equiv> \<lambda>k. wedge (V k)"
  shows "cinner (w k) (w k) = 1" and "cinner (w i) (w j) = - 1 / 3" and "k \<noteq> j \<Longrightarrow> cinner (w j) (w k) = - (e j k)\<^sup>2 / 3"
    and "(cmod (bilin (w i) (w j)))\<^sup>2 = 4 / 9 * (1 - (s i j)\<^sup>2)"
    and "k \<noteq> j \<Longrightarrow> k \<noteq> i \<Longrightarrow> cnj (bilin (w i) (w j)) * (bilin (w i) (w j) + bilin (w i) (w k) + bilin (w j) (w k))
        = 2 / 9 * (1 - (e j k)\<^sup>2) + 4 / 9 * of_real (s i j) * (e j k * of_real (tri_m s n k i j) - of_real (s i j))"
proof -
  note iso = plane_frameD(1)[OF F]
  show "cinner (w k) (w k) = 1" unfolding w_def cinner_wedge iso by (simp add: det2_def mat_def)
  have c: "cinner (w j) (w k) = - (e j k)\<^sup>2 / 3" if "j \<noteq> k" for j k
  proof -
    have "det2 (adj (V j) ** V k) = (e j k)\<^sup>2 * (pauli_mat (s j k) (n j k) $ 1 $ 1 * pauli_mat (s j k) (n j k) $ 2 $ 2
        - pauli_mat (s j k) (n j k) $ 1 $ 2 * pauli_mat (s j k) (n j k) $ 2 $ 1)"
      unfolding det2_def plane_dataD(6)[OF D that] by algebra
    thus ?thesis unfolding w_def cinner_wedge pauli_mat_det[OF plane_dataD(5)[OF D that]] by simp
  qed
  show "cinner (w i) (w j) = - 1 / 3" unfolding c[OF ji[symmetric]] st[OF ji] by simp
  show "k \<noteq> j \<Longrightarrow> cinner (w j) (w k) = - (e j k)\<^sup>2 / 3" by (rule c) simp
  note P = plane_dataD[OF D]
  have ee: "e j i = 1" using P(2)[OF ji[symmetric]] st[OF ji] by simp
  have Mij: "(adj (V i) ** V l) $ a $ b = pauli_mat (s i l) (n i l) $ a $ b" if "l \<noteq> i" for l a b
    using P(6)[OF that[symmetric]] st[OF that] by simp
  have Mji: "(adj (V j) ** V i) $ a $ b = pauli_mat (s i j) (n i j) $ a $ b" for a b
    using P(6)[OF ji] ee P(3)[OF ji] P(4)[OF ji] by simp
  have PP: "(A ** B) $ a $ b = (A' ** B') $ a $ b" if "\<And>a b. A $ a $ b = A' $ a $ b" "\<And>a b. B $ a $ b = B' $ a $ b" for A B A' B' :: "complex ^ 2 ^ 2" and a b
    unfolding mult_entry_2 that ..
  have q1: "cnj (bilin (w i) (w j)) * bilin (w i) (w j)
      = det2 (\<chi> a b. mat 1 $ a $ b - (pauli_mat (s i j) (n i j) ** pauli_mat (s i j) (n i j)) $ a $ b)"
    unfolding w_def bilin_products[OF iso] iso PP[OF Mji Mij[OF ji]] ..
  show "(cmod (bilin (w i) (w j)))\<^sup>2 = 4 / 9 * (1 - (s i j)\<^sup>2)"
  proof -
    have "complex_of_real ((cmod (bilin (w i) (w j)))\<^sup>2) = of_real (4 / 9 * (1 - (s i j)\<^sup>2))"
      unfolding complex_norm_square mult.commute[of _ "cnj _"] q1
      by (rule pauli_products(1)[OF P(5)[OF ji[symmetric]] P(5)[OF ji[symmetric]] P(5)[OF ji[symmetric]]])
    thus ?thesis unfolding of_real_eq_iff .
  qed
  assume kj: "k \<noteq> j" and ki: "k \<noteq> i"
  have jk: "j \<noteq> k" using kj by blast
  have q2: "cnj (bilin (w i) (w j)) * bilin (w i) (w k)
      = det2 (\<chi> a b. e j k * pauli_mat (s j k) (n j k) $ a $ b - (pauli_mat (s i j) (n i j) ** pauli_mat (s k i) (n k i)) $ a $ b)"
  proof -
    have "(adj (V i) ** V k) $ a $ b = pauli_mat (s k i) (n k i) $ a $ b" for a b
      unfolding Mij[OF ki] using P(3,4)[OF ki[symmetric]] by simp
    from PP[OF Mji this] show ?thesis unfolding w_def bilin_products[OF iso] P(6)[OF jk] by simp
  qed
  have q3: "cnj (bilin (w i) (w j)) * bilin (w j) (w k)
      = det2 (\<chi> a b. pauli_mat (s k i) (n k i) $ a $ b - e j k * (pauli_mat (s i j) (n i j) ** pauli_mat (s j k) (n j k)) $ a $ b)"
  proof -
    have a: "(adj (V i) ** V k) $ a $ b = pauli_mat (s k i) (n k i) $ a $ b" for a b
      unfolding Mij[OF ki] using P(3,4)[OF ki[symmetric]] by simp
    have "((adj (V i) ** V j) ** (adj (V j) ** V k)) $ a $ b = e j k * (pauli_mat (s i j) (n i j) ** pauli_mat (s j k) (n j k)) $ a $ b" for a b
      unfolding mult_entry_2 Mij[OF ji] P(6)[OF jk] by (simp add: algebra_simps)
    thus ?thesis unfolding w_def bilin_commute[of "wedge (V i)" "wedge (V j)"] bilin_products[OF iso] a by simp
  qed
  show "cnj (bilin (w i) (w j)) * (bilin (w i) (w j) + bilin (w i) (w k) + bilin (w j) (w k))
        = 2 / 9 * (1 - (e j k)\<^sup>2) + 4 / 9 * of_real (s i j) * (e j k * of_real (tri_m s n k i j) - of_real (s i j))"
    unfolding distrib_left q1 q2 q3 tri_m_def
    by (rule pauli_products(2)[OF P(5)[OF jk] P(5)[OF ki] P(5)[OF ji[symmetric]]])
qed

end
