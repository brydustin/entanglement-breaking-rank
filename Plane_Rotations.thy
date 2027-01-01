theory Plane_Rotations
  imports Contraction
begin

section \<open>The conditions of a plane in terms of the axes\<close>

lemma orthonormal_sum:
  fixes E :: "6 \<Rightarrow> real ^ 6" and u v :: "complex ^ 6"
  assumes E: "\<And>i j. E i \<bullet> E j = (if i = j then 1 else 0)"
  shows "(\<Sum>k\<in>UNIV. (\<Sum>l\<in>UNIV. u $ l * of_real (E k $ l)) * (\<Sum>l\<in>UNIV. v $ l * of_real (E k $ l))) = (\<Sum>l\<in>UNIV. u $ l * v $ l)"
proof -
  define M :: "real ^ 6 ^ 6" where "M = (\<chi> i. E i)"
  have "M ** transpose M = mat 1"
    unfolding vec_eq_iff matrix_matrix_mult_def transpose_def mat_def M_def using E by (simp add: inner_vec_def)
  hence "transpose M ** M = mat 1" using matrix_left_right_inverse by blast
  hence "(transpose M ** M) $ l $ l' = (if l = l' then 1 else 0)" for l l' by (simp add: mat_def)
  hence o: "(\<Sum>k\<in>UNIV. E k $ l * E k $ l') = (if l = l' then 1 else 0)" for l l'
    unfolding matrix_matrix_mult_def transpose_def M_def by simp
  have "(\<Sum>k\<in>UNIV. (\<Sum>l\<in>UNIV. u $ l * of_real (E k $ l)) * (\<Sum>l\<in>UNIV. v $ l * of_real (E k $ l)))
      = (\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. \<Sum>l'\<in>UNIV. u $ l * v $ l' * of_real (E k $ l * E k $ l'))"
    unfolding sum_product of_real_mult by (intro sum.cong[OF refl]) (simp only: mult_ac)
  also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>l'\<in>UNIV. \<Sum>k\<in>UNIV. u $ l * v $ l' * of_real (E k $ l * E k $ l'))"
    by (subst sum.swap, rule sum.cong[OF refl], rule sum.swap)
  also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>l'\<in>UNIV. if l = l' then u $ l * v $ l' else 0)"
    unfolding sum_distrib_left[symmetric] of_real_sum[symmetric] o by (intro sum.cong[OF refl]) simp
  finally show ?thesis by simp
qed

text \<open>The real bilinear form of the matrix \<open>rot z\<close>.\<close>

definition rot_row :: "complex ^ 4 \<Rightarrow> real ^ 6 \<Rightarrow> complex ^ 6" where
  "rot_row z x = (\<chi> l. \<Sum>j\<in>UNIV. of_real (x $ j) * rot z $ j $ l)"

definition rot_val :: "complex ^ 4 \<Rightarrow> real ^ 6 \<Rightarrow> real ^ 6 \<Rightarrow> complex" where
  "rot_val z x y = (\<Sum>l\<in>UNIV. rot_row z x $ l * of_real (y $ l))"

lemma rot_val_double: "rot_val z x y = (\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. of_real (x $ j) * of_real (y $ l) * rot z $ j $ l)"
  unfolding rot_val_def rot_row_def vec_lambda_beta sum_distrib_right
  by (subst sum.swap, intro sum.cong[OF refl]) (simp only: mult_ac)

lemma rot_val_antisymmetric: "rot_val z y x = - rot_val z x y"
proof -
  have "rot_val z y x = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. of_real (y $ j) * of_real (x $ l) * rot z $ j $ l)"
    unfolding rot_val_double by (rule sum.swap)
  also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. - (of_real (x $ l) * of_real (y $ j) * rot z $ l $ j))"
    by (intro sum.cong[OF refl]) (subst rot_antisymmetric, simp add: mult_ac)
  finally show ?thesis unfolding rot_val_double sum_negf .
qed

lemma rot_val_real: "rot_val z x y = of_real (Re (rot_val z x y))"
proof -
  have "cnj (rot_val z x y) = rot_val z x y" unfolding rot_val_double cnj_sum complex_cnj_mult rot_real complex_cnj_complex_of_real ..
  thus ?thesis by (simp add: complex_eq_iff)
qed

lemma rot_val_uminus: "rot_val z (- x) y = - rot_val z x y" "rot_val z x (- y) = - rot_val z x y"
  unfolding rot_val_double by (simp_all add: sum_negf)

lemma rot_row_square: "(\<Sum>l\<in>UNIV. rot_row z x $ l * rot_row z y $ l) = of_real (x \<bullet> y) * (cinner z z)\<^sup>2"
proof -
  have "(\<Sum>l\<in>UNIV. rot_row z x $ l * rot_row z y $ l)
      = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. of_real (x $ j) * of_real (y $ k) * (rot z $ j $ l * rot z $ k $ l))"
    unfolding rot_row_def vec_lambda_beta sum_product by (intro sum.cong[OF refl]) (simp only: mult_ac)
  also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. of_real (x $ j) * of_real (y $ k) * (rot z $ j $ l * rot z $ k $ l))"
    by (subst sum.swap, rule sum.cong[OF refl], rule sum.swap)
  also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. if j = k then of_real (x $ j) * of_real (y $ k) * (cinner z z)\<^sup>2 else 0)"
    unfolding sum_distrib_left[symmetric] rot_square by (intro sum.cong[OF refl]) simp
  also have "\<dots> = of_real (x \<bullet> y) * (cinner z z)\<^sup>2" by (simp add: inner_vec_def sum_distrib_right)
  finally show ?thesis .
qed

lemma rot_row_mixed:
  fixes y z :: "complex ^ 4"
  defines "w \<equiv> wedge (\<chi> a b. if b = 1 then z $ a else y $ a)"
  shows "(\<Sum>l\<in>UNIV. rot_row z x $ l * rot_row y x $ l)
    = of_real (x \<bullet> x) * (2 * (cinner z y * cinner y z) - cinner z z * cinner y y) + 4 * of_real ((cmod (\<Sum>j\<in>UNIV. w $ j * of_real (x $ j)))\<^sup>2)"
proof -
  let ?c = "2 * (cinner z y * cinner y z) - cinner z z * cinner y y" and ?W = "\<Sum>j\<in>UNIV. w $ j * of_real (x $ j)"
  define P where "P = (\<Sum>l\<in>UNIV. rot_row z x $ l * rot_row y x $ l)"
  have 1: "P = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. of_real (x $ j) * of_real (x $ k) * (\<Sum>l\<in>UNIV. rot z $ j $ l * rot y $ k $ l))"
  proof -
    have "P = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. of_real (x $ j) * of_real (x $ k) * (rot z $ j $ l * rot y $ k $ l))"
      unfolding P_def rot_row_def vec_lambda_beta sum_product by (intro sum.cong[OF refl]) (simp only: mult_ac)
    also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. of_real (x $ j) * of_real (x $ k) * (rot z $ j $ l * rot y $ k $ l))"
      by (subst sum.swap, rule sum.cong[OF refl], rule sum.swap)
    finally show ?thesis unfolding sum_distrib_left[symmetric] .
  qed
  have 2: "P = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. of_real (x $ j) * of_real (x $ k) * (\<Sum>l\<in>UNIV. rot z $ k $ l * rot y $ j $ l))"
    unfolding 1 by (subst sum.swap, intro sum.cong[OF refl]) (simp only: mult_ac)
  have "2 * P = P + P" by simp
  also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. of_real (x $ j) * of_real (x $ k) * (\<Sum>l\<in>UNIV. rot z $ j $ l * rot y $ k $ l + rot z $ k $ l * rot y $ j $ l))"
    by (subst 1, subst 2) (simp only: sum.distrib distrib_left)
  also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. (if j = k then 2 * ?c * (of_real (x $ j) * of_real (x $ k)) else 0)
       + 4 * ((w $ j * of_real (x $ j)) * cnj (w $ k * of_real (x $ k))) + 4 * ((w $ k * of_real (x $ k)) * cnj (w $ j * of_real (x $ j))))"
    unfolding rot_mixed w_def[symmetric] complex_cnj_mult complex_cnj_complex_of_real
    by (intro sum.cong[OF refl]) (simp add: algebra_simps)
  also have "\<dots> = 2 * ?c * of_real (x \<bullet> x) + 4 * (?W * cnj ?W) + 4 * (?W * cnj ?W)"
  proof -
    have a: "(\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. 4 * ((w $ j * of_real (x $ j)) * cnj (w $ k * of_real (x $ k)))) = 4 * (?W * cnj ?W)"
      unfolding sum_distrib_left[symmetric] cnj_sum sum_product ..
    have b: "(\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. 4 * ((w $ k * of_real (x $ k)) * cnj (w $ j * of_real (x $ j)))) = 4 * (?W * cnj ?W)"
      by (subst sum.swap) (rule a)
    have c: "(\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. (if j = k then 2 * ?c * (of_real (x $ j) * of_real (x $ k)) else 0)) = 2 * ?c * of_real (x \<bullet> x)"
      by (simp add: inner_vec_def sum_distrib_left)
    show ?thesis unfolding sum.distrib a b c ..
  qed
  also have "?W * cnj ?W = of_real ((cmod ?W)\<^sup>2)" by (rule complex_norm_square[symmetric])
  finally have "2 * P = 2 * (of_real (x \<bullet> x) * ?c + 4 * of_real ((cmod ?W)\<^sup>2))" by (simp add: algebra_simps)
  hence "P = of_real (x \<bullet> x) * ?c + 4 * of_real ((cmod ?W)\<^sup>2)" by (simp only: mult_cancel_left) simp
  thus ?thesis unfolding P_def .
qed

lemma rot_form_axes:
  fixes u :: "complex ^ 6" and a b :: "real ^ 6"
  assumes u: "\<And>j. of_real (sqrt 6) * u $ j = p * of_real (a $ j) + q * of_real (b $ j)" and p: "cmod p = 1" and q: "cmod q = 1"
    and z: "cinner z z = 1" and aa: "a \<bullet> a = 1" and bb: "b \<bullet> b = 1" and ab: "a \<bullet> b = 0"
  shows "6 * rot_form z u u = 2 + 2 * of_real (Im (p * cnj q)) * rot_val z a b"
proof -
  have r6: "complex_of_real (sqrt 6) * of_real (sqrt 6) = 6" by (simp add: of_real_mult[symmetric] del: of_real_mult)
  have pq: "p * cnj p = 1" "q * cnj q = 1" using p q by (simp_all only: complex_norm_square[symmetric]) simp_all
  let ?G = "\<lambda>x y :: real ^ 6. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. of_real (x $ j) * of_real (y $ k) * ((if j = k then 1 else 0) + \<i> * rot z $ j $ k)"
  have G: "?G x y = of_real (x \<bullet> y) + \<i> * rot_val z x y" for x y
  proof -
    have "?G x y = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. (if j = k then of_real (x $ j) * of_real (y $ k) else 0) + \<i> * (of_real (x $ j) * of_real (y $ k) * rot z $ j $ k))"
      by (intro sum.cong[OF refl]) (simp add: algebra_simps)
    also have "\<dots> = (\<Sum>j\<in>UNIV. of_real (x $ j) * of_real (y $ j)) + \<i> * rot_val z x y"
      unfolding sum.distrib rot_val_double sum_distrib_left by simp
    finally show ?thesis by (simp add: inner_vec_def)
  qed
  have J0: "rot_val z x x = 0" for x using rot_val_antisymmetric[of z x x] by simp
  have "6 * rot_form z u u = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. cnj (of_real (sqrt 6) * u $ j) * (of_real (sqrt 6) * u $ k) * ((if j = k then 1 else 0) + \<i> * rot z $ j $ k))"
    unfolding rot_form_def z r6[symmetric] sum_distrib_left complex_cnj_mult complex_cnj_complex_of_real by (intro sum.cong[OF refl]) (simp only: mult_ac)
  also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. cnj p * p * (of_real (a $ j) * of_real (a $ k) * ((if j = k then 1 else 0) + \<i> * rot z $ j $ k))
       + cnj p * q * (of_real (a $ j) * of_real (b $ k) * ((if j = k then 1 else 0) + \<i> * rot z $ j $ k))
       + cnj q * p * (of_real (b $ j) * of_real (a $ k) * ((if j = k then 1 else 0) + \<i> * rot z $ j $ k))
       + cnj q * q * (of_real (b $ j) * of_real (b $ k) * ((if j = k then 1 else 0) + \<i> * rot z $ j $ k)))"
    unfolding u complex_cnj_add complex_cnj_mult complex_cnj_complex_of_real by (intro sum.cong[OF refl]) algebra
  also have "\<dots> = cnj p * p * ?G a a + cnj p * q * ?G a b + cnj q * p * ?G b a + cnj q * q * ?G b b"
    unfolding sum.distrib sum_distrib_left ..
  also have "\<dots> = p * cnj p + q * cnj q + \<i> * (cnj p * q - p * cnj q) * rot_val z a b"
    unfolding G aa bb ab inner_commute[of b a] J0 rot_val_antisymmetric[of z b a] by (simp add: algebra_simps)
  also have "\<i> * (cnj p * q - p * cnj q) = 2 * of_real (Im (p * cnj q))" by (simp add: complex_eq_iff)
  finally show ?thesis unfolding pq by simp
qed

lemma rot_form_half_sum:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 4"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and e1: "e i k = 1" and ik: "i \<noteq> k" and x: "norm \<xi> = 1"
  shows "rot_form (V i *v \<xi>) (half_sum V i k) (half_sum V i k) = (1 + of_real (s i k) * quad_form (pauli_mat (s i k) (n i k)) \<xi>) / 3"
    and "cinner (V i *v \<xi>) (V i *v \<xi>) = 1"
proof -
  define z where "z = V i *v \<xi>"
  let ?w = "\<lambda>k. wedge (V k)" and ?Z = "pauli_mat (s i k) (n i k)"
  define B where "B W \<alpha> = (\<Sum>b\<in>UNIV. cnj (z $ b) * W $ b $ \<alpha>)" for W :: "complex ^ 2 ^ 4" and \<alpha>
  have ct: "cinner (contract z V') (contract z W) = cnj (B V' 2) * B W 2 * (adj V' ** W) $ 1 $ 1 - cnj (B V' 2) * B W 1 * (adj V' ** W) $ 1 $ 2
      - cnj (B V' 1) * B W 2 * (adj V' ** W) $ 2 $ 1 + cnj (B V' 1) * B W 1 * (adj V' ** W) $ 2 $ 2" for V' W
    unfolding cinner_def contract_def vec_lambda_beta B_def[symmetric] product_entry sum_4 complex_cnj_diff complex_cnj_mult by algebra
  have Bk: "B (V l) \<alpha> = cnj (\<xi> $ 1) * (adj (V i) ** V l) $ 1 $ \<alpha> + cnj (\<xi> $ 2) * (adj (V i) ** V l) $ 2 $ \<alpha>" for l \<alpha>
    unfolding B_def z_def matrix_vector_mult_def vec_lambda_beta sum_2 product_entry sum_4 complex_cnj_add complex_cnj_mult by algebra
  have I: "(adj (V l) ** V l) $ a $ b = (if a = b then 1 else 0)" for l a b using plane_frameD(1)[OF F, of l] by (simp add: mat_def)
  have Zk: "(adj (V i) ** V k) $ a $ b = ?Z $ a $ b" for a b using plane_dataD(6)[OF D ik] e1 by simp
  have xx: "cnj (\<xi> $ 1) * \<xi> $ 1 + cnj (\<xi> $ 2) * \<xi> $ 2 = 1"
  proof -
    have "(cmod (\<xi> $ 1))\<^sup>2 + (cmod (\<xi> $ 2))\<^sup>2 = 1" using x unfolding norm_vec_def L2_set_def by (simp add: sum_2)
    hence "of_real ((cmod (\<xi> $ 1))\<^sup>2 + (cmod (\<xi> $ 2))\<^sup>2) = (1 :: complex)" by simp
    thus ?thesis unfolding of_real_add complex_norm_square by (simp add: mult.commute)
  qed
  have bi: "B (V i) 1 = cnj (\<xi> $ 1)" "B (V i) 2 = cnj (\<xi> $ 2)" unfolding Bk I by simp_all
  have bk: "B (V k) \<alpha> = cnj (\<xi> $ 1) * ?Z $ 1 $ \<alpha> + cnj (\<xi> $ 2) * ?Z $ 2 $ \<alpha>" for \<alpha> unfolding Bk Zk ..
  have h: "cnj (?Z $ a $ b) = ?Z $ b $ a" for a b by (rule pauli_mat_cnj)
  note dt = pauli_mat_det[OF plane_dataD(5)[OF D ik]]
  have tr: "?Z $ 1 $ 1 + ?Z $ 2 $ 2 = 2 / 3 * of_real (s i k)" unfolding pauli_mat_entries by (simp add: complex_eq_iff)
  have c1: "cinner (contract z (V i)) (contract z (V i)) = 1" unfolding ct I bi using xx by (simp add: ac_simps)
  have c2: "cinner (contract z (V i)) (contract z (V k)) = - 1 / 3"
  proof -
    have "cinner (contract z (V i)) (contract z (V k)) = (cnj (\<xi> $ 1) * \<xi> $ 1 + cnj (\<xi> $ 2) * \<xi> $ 2) * (?Z $ 1 $ 1 * ?Z $ 2 $ 2 - ?Z $ 1 $ 2 * ?Z $ 2 $ 1)"
      unfolding ct Zk bi bk complex_cnj_cnj by algebra
    thus ?thesis unfolding xx dt by simp
  qed
  have c4: "cinner (contract z (V k)) (contract z (V k)) = 1 / 3 + 2 / 3 * of_real (s i k) * quad_form ?Z \<xi>"
  proof -
    have "cinner (contract z (V k)) (contract z (V k)) = (?Z $ 1 $ 1 + ?Z $ 2 $ 2) * quad_form ?Z \<xi>
        - (cnj (\<xi> $ 1) * \<xi> $ 1 + cnj (\<xi> $ 2) * \<xi> $ 2) * (?Z $ 1 $ 1 * ?Z $ 2 $ 2 - ?Z $ 1 $ 2 * ?Z $ 2 $ 1)"
      unfolding ct I bk quad_form_def sum_2 complex_cnj_add complex_cnj_mult complex_cnj_cnj h if_True if_False by (simp, algebra)
    thus ?thesis unfolding xx dt tr by simp
  qed
  have c3: "cinner (contract z (V k)) (contract z (V i)) = - 1 / 3" unfolding cinner_commute[of "contract z (V k)"] c2 by simp
  have "rot_form z (half_sum V i k) (half_sum V i k) = (rot_form z (?w i) (?w i) + rot_form z (?w i) (?w k) + rot_form z (?w k) (?w i) + rot_form z (?w k) (?w k)) / 4"
    unfolding rot_form_def half_sum_def vec_lambda_beta sum.distrib[symmetric] sum_divide_distrib by (intro sum.cong[OF refl]) (simp add: field_simps)
  also have "\<dots> = (1 + of_real (s i k) * quad_form ?Z \<xi>) / 3" unfolding rot_form_wedge c1 c2 c3 c4 by (simp add: field_simps)
  finally show "rot_form (V i *v \<xi>) (half_sum V i k) (half_sum V i k) = (1 + of_real (s i k) * quad_form ?Z \<xi>) / 3" unfolding z_def .
  have "cinner z z = B (V i) 1 * \<xi> $ 1 + B (V i) 2 * \<xi> $ 2"
    unfolding B_def cinner_def sum_4 by (simp add: z_def matrix_vector_mult_def sum_2 algebra_simps)
  thus "cinner (V i *v \<xi>) (V i *v \<xi>) = 1" unfolding bi using xx z_def by simp
qed

end
