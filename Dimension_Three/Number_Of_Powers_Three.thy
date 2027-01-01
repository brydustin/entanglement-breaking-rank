theory Number_Of_Powers_Three
  imports Two_Dimensional_First_System Two_Powers_Dimension_Three Entanglement_Breaking_Rank.Number_Of_Powers
begin

section \<open>In dimension three exactly three powers are needed\<close>

theorem number_of_powers_three: "number_of_powers TYPE(3) = 3"
proof (rule antisym)
  have "powers_decide TYPE(3) 3" unfolding powers_decide_def
  proof (intro allI impI)
    fix A B :: "3 \<times> 3 \<Rightarrow> complex ^ 3 ^ 3" and k
    assume c: "channel A" "channel B" and e: "\<forall>k. 1 \<le> k \<and> k \<le> 3 \<longrightarrow> power_system A k = power_system B k"
    have "power_system A 1 = power_system B 1" "power_system A 2 = power_system B 2" "power_system A 3 = power_system B 3" using e by simp_all
    thus "power_system A k = power_system B k" by (rule three_powers_determine_all[OF c])
  qed
  thus "number_of_powers TYPE(3) \<le> 3" by (rule number_of_powers_le)
  obtain A B :: "bool \<Rightarrow> complex ^ 3 ^ 3" where c: "channel A" "channel B" and e: "power_system A 1 = power_system B 1" "power_system A 2 = power_system B 2"
    and ne: "\<forall>k\<ge>3. power_system A k \<noteq> power_system B k" using two_powers_are_not_enough by blast
  have "2 < number_of_powers TYPE(3)"
  proof (rule number_of_powers_gt[OF c, where l = 3])
    show "power_system A 3 \<noteq> power_system B 3" using ne by blast
    fix k :: nat assume "1 \<le> k" "k \<le> 2"
    hence "k = 1 \<or> k = 2" by linarith
    thus "power_system A k = power_system B k" using e by blast
  qed
  thus "3 \<le> number_of_powers TYPE(3)" by simp
qed

end
