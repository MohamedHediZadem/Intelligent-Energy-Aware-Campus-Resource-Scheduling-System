/* ============================================================
   Intelligent Energy-Aware Campus Resource Scheduling System
   Logic Programming Project - Spring 2026
   Students: Mohamed Hedi Zadem & Yassine Allouch - GL3/1
   ============================================================

   HOW TO RUN (SWI-Prolog):
     ?- consult('scheduler.pl').
     ?- main.                        % run one feasible schedule
     ?- best_schedule_main.          % find + display the optimal schedule
   ============================================================ */

:- use_module(library(lists)).

/* ============================================================
   SECTION 1: KNOWLEDGE BASE
   ============================================================ */

%% building(ID, Name, DailyEnergyMax)
building(b1, 'Science Building', 500).
building(b2, 'Engineering Hall', 400).
building(b3, 'Liberal Arts',     300).

%% room(ID, Capacity, EquipType, BuildingID, HourlyEnergyCost)
room(r1, 40, projector,  b1, 5).
room(r2, 30, projector,  b1, 5).
room(r3, 60, lab_equip,  b1, 12).
room(r4, 50, projector,  b2, 6).
room(r5, 25, whiteboard, b2, 3).
room(r6, 80, projector,  b2, 7).
room(r7, 35, whiteboard, b3, 3).
room(r8, 20, projector,  b3, 4).

%% timeslot(ID, Day, Hour)
timeslot(t1,  monday,    8).
timeslot(t2,  monday,    10).
timeslot(t3,  monday,    14).
timeslot(t4,  tuesday,   8).
timeslot(t5,  tuesday,   10).
timeslot(t6,  tuesday,   14).
timeslot(t7,  wednesday, 8).
timeslot(t8,  wednesday, 10).
timeslot(t9,  wednesday, 14).
timeslot(t10, thursday,  8).
timeslot(t11, thursday,  10).
timeslot(t12, thursday,  14).
timeslot(t13, friday,    8).
timeslot(t14, friday,    10).

%% group(ID, Name, Size)
group(g1, 'GL3/1', 35).
group(g2, 'GL3/2', 30).
group(g3, 'RT3/1', 25).
group(g4, 'INFO3',  40).

%% course(ID, Name, WeeklySessions, Duration, GroupID, EquipRequired, Enrollment, InstructorAvail)
%% InstructorAvail: list of timeslot IDs when the instructor is available
course(c1, 'Logic Programming',    2, 2, g1, projector,  35, [t1,t2,t3,t4,t5,t7,t8,t10]).
course(c2, 'Database Systems',     2, 2, g1, projector,  35, [t2,t4,t6,t8,t10,t12]).
course(c3, 'Networks',             2, 2, g2, projector,  30, [t1,t3,t5,t7,t9,t11]).
course(c4, 'Algorithm Lab',        1, 2, g2, lab_equip,  30, [t2,t5,t8,t11]).
course(c5, 'Operating Systems',    2, 2, g3, whiteboard, 25, [t1,t4,t7,t10,t13]).
course(c6, 'Software Engineering', 2, 2, g3, projector,  25, [t3,t6,t9,t12,t14]).
course(c7, 'AI Fundamentals',      2, 2, g4, projector,  40, [t1,t2,t5,t8,t11,t13]).
course(c8, 'Web Technologies',     1, 2, g4, projector,  40, [t4,t7,t10,t14]).

%% ---- Accessor helpers ----
course_group(C, G)        :- course(C, _, _, _, G, _, _, _).
course_sessions(C, S)     :- course(C, _, S, _, _, _, _, _).
course_duration(C, D)     :- course(C, _, _, D, _, _, _, _).
course_equip(C, E)        :- course(C, _, _, _, _, E, _, _).
course_enrollment(C, N)   :- course(C, _, _, _, _, _, N, _).
course_avail(C, Avail)    :- course(C, _, _, _, _, _, _, Avail).

room_capacity(R, Cap)     :- room(R, Cap, _, _, _).
room_equip(R, E)          :- room(R, _, E, _, _).
room_building(R, B)       :- room(R, _, _, B, _).
room_energy_cost(R, Eps)  :- room(R, _, _, _, Eps).

building_emax(B, Emax)    :- building(B, _, Emax).
slot_day(T, D)            :- timeslot(T, D, _).

/* ============================================================
   SECTION 2: MILESTONE 1
   Knowledge Modeling & Constraint Enforcement
   ============================================================ */

%% ----------------------------------------------------------
%% 2.1 Session list generation
%%     session(CourseID, SessionIndex)  for k = 1..s_i
%% ----------------------------------------------------------

%% all_sessions(-Sessions)
%% Produces the flat list of all sessions to schedule.
all_sessions(Sessions) :-
    findall(C, course(C,_,_,_,_,_,_,_), Courses),
    courses_to_sessions(Courses, Sessions).

courses_to_sessions([], []).
courses_to_sessions([C|Cs], All) :-
    course_sessions(C, N),
    make_sessions(C, 1, N, CSessions),
    courses_to_sessions(Cs, Rest),
    append(CSessions, Rest, All).

%% make_sessions(+C, +K, +N, -List)
%% Base case: index exceeded
make_sessions(_, K, N, []) :- K > N, !.
make_sessions(C, K, N, [session(C,K)|T]) :-
    K =< N,
    K1 is K + 1,
    make_sessions(C, K1, N, T).

%% ----------------------------------------------------------
%% 2.2 Core assignment predicate (constraint-first / early failure)
%%
%%   assign_session(+Session, +PrevAssigns, +EnergyAcc, -Assignment, -NewEnergyAcc)
%%
%%   EnergyAcc is a list of  building-day-energy accumulators:
%%   [ bde(BuildingID, Day, AccEnergy) | ... ]
%%   This lets energy be checked DURING construction, not after.
%% ----------------------------------------------------------

assign_session(session(C, K), PrevAssigns, EAcc, assign(C, K, R, T), NewEAcc) :-
    % -- choose room --
    room(R, _, _, _, _),
    % -- choose time slot within instructor availability --
    course_avail(C, Avail),
    member(T, Avail),

    %% ---- HARD CONSTRAINTS (ordered cheapest first) ----

    %% C1: equipment match  (pure unification, cheapest)
    check_equip(C, R),

    %% C2: capacity >= enrollment
    check_capacity(C, R),

    %% C3: no room-time conflict
    check_no_room_conflict(R, T, PrevAssigns),

    %% C4: no group-time conflict
    check_no_group_conflict(C, T, PrevAssigns),

    %% C5: instructor availability (already guaranteed by member(T,Avail) above,
    %%     kept explicit for documentation)
    check_instructor_avail(C, T),

    %% C6: building energy budget (checked DURING construction via accumulator)
    room_building(R, B),
    slot_day(T, D),
    course_duration(C, Dur),
    room_energy_cost(R, Eps),
    SessionEnergy is Eps * Dur,
    check_and_update_energy(B, D, SessionEnergy, EAcc, NewEAcc).

%% ------ Individual constraint predicates ------

%% C1 - Equipment
check_equip(C, R) :-
    course_equip(C, Eq),
    room_equip(R, Eq).

%% C2 - Capacity
check_capacity(C, R) :-
    course_enrollment(C, Enroll),
    room_capacity(R, Cap),
    Cap >= Enroll.

%% C3 - Room-time conflict:  same room cannot appear at same time
check_no_room_conflict(_, _, []).
check_no_room_conflict(R, T, [assign(_, _, R2, T2) | Rest]) :-
    \+ (R == R2, T == T2),
    check_no_room_conflict(R, T, Rest).

%% C4 - Group-time conflict: same group cannot have two sessions at same time
check_no_group_conflict(_, _, []).
check_no_group_conflict(C, T, [assign(C2, _, _, T2) | Rest]) :-
    ( T == T2 ->
        course_group(C,  G1),
        course_group(C2, G2),
        G1 \== G2          % different groups: OK
    ;
        true               % different time: no conflict
    ),
    check_no_group_conflict(C, T, Rest).

%% C5 - Instructor availability
check_instructor_avail(C, T) :-
    course_avail(C, Avail),
    member(T, Avail).

%% ------ Energy accumulator management ------
%%
%% The accumulator is a list of bde(Building, Day, CurrentEnergy).
%% check_and_update_energy/5 adds SessionEnergy to the relevant entry
%% and fails immediately if the new total exceeds Emax.

check_and_update_energy(B, D, AddEnergy, EAcc, NewEAcc) :-
    building_emax(B, Emax),
    update_bde(B, D, AddEnergy, Emax, EAcc, NewEAcc).

%% update_bde/6 - find or create the bde(B,D,_) entry and verify limit
update_bde(B, D, Add, Emax, [], [bde(B, D, Add)]) :-
    Add =< Emax.           % new entry: first session in this building/day
update_bde(B, D, Add, Emax, [bde(B, D, Old) | Rest], [bde(B, D, New) | Rest]) :-
    !,
    New is Old + Add,
    New =< Emax.           % existing entry: must not exceed limit
update_bde(B, D, Add, Emax, [Other | Rest], [Other | NewRest]) :-
    update_bde(B, D, Add, Emax, Rest, NewRest).

%% ----------------------------------------------------------
%% 2.3 Schedule generation
%% ----------------------------------------------------------

%% assign_all(+Sessions, +PrevAssigns, +EnergyAcc, -Assignments)
assign_all([], Prev, _, Prev).
assign_all([S | Ss], Prev, EAcc, Final) :-
    assign_session(S, Prev, EAcc, A, NewEAcc),
    assign_all(Ss, [A | Prev], NewEAcc, Final).

%% generate_schedule(-Schedule)
%% Entry point for Milestone 1 (no energy enforcement) - kept for testing
generate_schedule_noE(Schedule) :-
    all_sessions(Sessions),
    assign_all_noE(Sessions, [], Schedule).

assign_all_noE([], Acc, Acc).
assign_all_noE([S | Ss], Acc, Final) :-
    assign_session_noE(S, Acc, A),
    assign_all_noE(Ss, [A | Acc], Final).

assign_session_noE(session(C, K), Prev, assign(C, K, R, T)) :-
    room(R, _, _, _, _),
    course_avail(C, Avail),
    member(T, Avail),
    check_equip(C, R),
    check_capacity(C, R),
    check_no_room_conflict(R, T, Prev),
    check_no_group_conflict(C, T, Prev),
    check_instructor_avail(C, T).

%% generate_schedule(-Schedule)
%% Full version: energy enforced DURING construction (Milestone 2 spec)
generate_schedule(Schedule) :-
    all_sessions(Sessions),
    assign_all(Sessions, [], [], Schedule).

/* ============================================================
   SECTION 3: MILESTONE 2
   Energy Modeling & Quantitative Reasoning
   ============================================================ */

%% session_energy(+Assign, -Energy)
%% Energy consumed by one session = eps(rj) x di
session_energy(assign(C, _, R, _), Energy) :-
    room_energy_cost(R, Eps),
    course_duration(C, D),
    Energy is Eps * D.

%% building_day_energy(+Schedule, +Building, +Day, -Energy)
%% E(bl, d) = Sum eps(rj)_di  for sessions in bl on day d
building_day_energy(Schedule, B, Day, Energy) :-
    findall(E,
        ( member(assign(C, _, R, T), Schedule),
          room_building(R, B),
          slot_day(T, Day),
          session_energy(assign(C, _, R, T), E)
        ),
        Energies),
    my_sum(Energies, Energy).

%% total_weekly_energy(+Schedule, -Total)
%% E_total = SumSum E(bl, d)
total_weekly_energy(Schedule, Total) :-
    findall(E,
        ( member(A, Schedule),
          session_energy(A, E)
        ),
        Energies),
    my_sum(Energies, Total).

%% verify_energy_constraints(+Schedule)
%% Post-hoc verification (for testing / reporting only).
%% The actual enforcement happens during construction via the accumulator.
verify_energy_constraints(Schedule) :-
    findall(B, building(B, _, _), Buildings),
    all_days(Days),
    forall(
        ( member(B, Buildings), member(D, Days) ),
        ( building_day_energy(Schedule, B, D, E),
          building_emax(B, Emax),
          ( E =< Emax -> true
          ; format('VIOLATION: ~w on ~w: ~w > ~w~n', [B, D, E, Emax]), fail
          )
        )
    ).

%% all_days(-Days)  - sorted unique day list
all_days(Days) :-
    findall(D, timeslot(_, D, _), Ds),
    sort(Ds, Days).

/* ============================================================
   SECTION 4: MILESTONE 3
   Optimization, Fairness & Multi-Criteria Evaluation
   ============================================================ */

%% ----------------------------------------------------------
%% 4.1  Metric 1 - Total energy (min E_total)
%% ----------------------------------------------------------
score_energy(Schedule, E) :-
    total_weekly_energy(Schedule, E).

%% ----------------------------------------------------------
%% 4.2  Metric 2 - Daily load imbalance
%%   Imbalance = Sum_{d _ Days} (E_max_day _ E_min_day)
%%   (sum of daily spread, not just overall max-min)
%% ----------------------------------------------------------
imbalance_score(Schedule, Imbalance) :-
    all_days(Days),
    findall(Spread,
        ( member(D, Days),
          daily_building_energies(Schedule, D, Energies),
          ( Energies = [] ->
              Spread = 0
          ;
              my_max(Energies, Emax),
              my_min(Energies, Emin),
              Spread is Emax - Emin
          )
        ),
        Spreads),
    my_sum(Spreads, Imbalance).

%% daily_building_energies(+Schedule, +Day, -Energies)
%% One energy value per building for the given day
daily_building_energies(Schedule, Day, Energies) :-
    findall(B, building(B, _, _), Buildings),
    findall(E,
        ( member(B, Buildings),
          building_day_energy(Schedule, B, Day, E)
        ),
        Energies).

%% ----------------------------------------------------------
%% 4.3  Metric 3 - Room usage fairness (variance)
%%   Var(R) = (1/m) Sum (Usage(rj) _ mu)2
%% ----------------------------------------------------------
room_usage_variance(Schedule, Variance) :-
    findall(R, room(R, _, _, _, _), Rooms),
    length(Rooms, M),
    M > 0,
    findall(Usage,
        ( member(R, Rooms),
          findall(1, member(assign(_, _, R, _), Schedule), Ones),
          length(Ones, Usage)
        ),
        Usages),
    my_sum(Usages, SumU),
    Mu is SumU / M,
    findall(Sq,
        ( member(U, Usages),
          Sq is (U - Mu) * (U - Mu)
        ),
        Squares),
    my_sum(Squares, SumSq),
    Variance is SumSq / M.

%% ----------------------------------------------------------
%% 4.4  Combined weighted score  (lower = better)
%% ----------------------------------------------------------
schedule_score(Schedule, Score) :-
    score_energy(Schedule, E),
    imbalance_score(Schedule, I),
    room_usage_variance(Schedule, V),
    Score is E * 1.0 + I * 2.0 + V * 0.5.

%% ----------------------------------------------------------
%% 4.5  Declarative best-schedule selection
%%
%% Collects all feasible schedules with their scores using findall,
%% then picks the minimum with find_minimum/3.
%% This avoids reintroducing combinatorial explosion during comparison.
%% ----------------------------------------------------------

find_best_schedule(Best, BestScore) :-
    findall(Score-S,
        ( generate_schedule(S),
          schedule_score(S, Score)
        ),
        Pairs),
    Pairs \= [],
    find_minimum(Pairs, BestScore-Best).

%% find_minimum(+Pairs, -Min)
%% Pairs: list of Score-Schedule pairs; returns the pair with lowest Score
find_minimum([Only], Only) :- !.
find_minimum([S-Sched | Rest], Min) :-
    find_minimum(Rest, BestRest),
    BestRest = BS-_,
    ( S =< BS ->
        Min = S-Sched
    ;
        Min = BestRest
    ).

%% compare_schedules(+S1, +S2, -Better)
%% Declaratively returns the better of two schedules
compare_schedules(S1, S2, Better) :-
    schedule_score(S1, Score1),
    schedule_score(S2, Score2),
    ( Score1 =< Score2 -> Better = S1 ; Better = S2 ).

/* ============================================================
   SECTION 5: VIOLATION DETECTION (Meta-level)
   ============================================================ */

%% detect_violations(+Schedule, -Violations)
%% Returns a list of all constraint violations found in a schedule.
%% Useful for testing/debugging externally provided schedules.
detect_violations(Schedule, Violations) :-
    findall(V, detect_violation(Schedule, V), Violations).

%% Room-time conflict
detect_violation(Schedule, room_time_conflict(R, T, C1, C2)) :-
    member(assign(C1, _, R, T), Schedule),
    member(assign(C2, _, R, T), Schedule),
    C1 \== C2.

%% Group-time conflict
detect_violation(Schedule, group_time_conflict(G, T, C1, C2)) :-
    member(assign(C1, _, _, T), Schedule),
    member(assign(C2, _, _, T), Schedule),
    C1 \== C2,
    course_group(C1, G),
    course_group(C2, G).

%% Capacity violation
detect_violation(Schedule, capacity_violation(C, R)) :-
    member(assign(C, _, R, _), Schedule),
    \+ check_capacity(C, R).

%% Equipment violation
detect_violation(Schedule, equipment_violation(C, R)) :-
    member(assign(C, _, R, _), Schedule),
    \+ check_equip(C, R).

%% Instructor availability violation
detect_violation(Schedule, availability_violation(C, T)) :-
    member(assign(C, _, _, T), Schedule),
    \+ check_instructor_avail(C, T).

%% Energy violation
detect_violation(Schedule, energy_violation(B, D, E, Emax)) :-
    building(B, _, Emax),
    all_days(Days),
    member(D, Days),
    building_day_energy(Schedule, B, D, E),
    E > Emax.

/* ============================================================
   SECTION 6: REPORTING & OUTPUT
   ============================================================ */

%% print_schedule(+Schedule)
print_schedule(Schedule) :-
    nl,
    write('========================================'), nl,
    write('           WEEKLY SCHEDULE              '), nl,
    write('========================================'), nl,
    forall(
        member(assign(C, K, R, T), Schedule),
        ( course(C, CName, _, _, G, _, _, _),
          room(R, _, _, B, _),
          building(B, BName, _),
          group(G, GName, _),
          timeslot(T, Day, Hour),
          format('  [~w | Session ~w] Group: ~w | Room ~w (~w) | ~w ~w:00~n',
                 [CName, K, GName, R, BName, Day, Hour])
        )
    ).

%% print_energy_report(+Schedule)
print_energy_report(Schedule) :-
    nl,
    write('========================================'), nl,
    write('           ENERGY REPORT                '), nl,
    write('========================================'), nl,
    total_weekly_energy(Schedule, Total),
    format('  Total weekly campus energy: ~w units~n~n', [Total]),
    findall(B, building(B, _, _), Buildings),
    all_days(Days),
    forall(
        member(B, Buildings),
        ( building(B, BName, Emax),
          format('  Building: ~w (limit: ~w)~n', [BName, Emax]),
          forall(
              member(D, Days),
              ( building_day_energy(Schedule, B, D, E),
                ( E > 0 ->
                    format('    ~w : ~w units~n', [D, E])
                ;   true
                )
              )
          ),
          nl
        )
    ).

%% print_scores(+Schedule)
print_scores(Schedule) :-
    nl,
    write('========================================'), nl,
    write('        OPTIMIZATION SCORES             '), nl,
    write('========================================'), nl,
    score_energy(Schedule, E),
    imbalance_score(Schedule, I),
    room_usage_variance(Schedule, V),
    schedule_score(Schedule, S),
    format('  Energy Score     (w=1.0): ~4f~n', [E]),
    format('  Imbalance Score  (w=2.0): ~4f~n', [I]),
    format('  Variance Score   (w=0.5): ~4f~n', [V]),
    format('  ----------------------------------------~n'),
    format('  Combined Score          : ~4f~n', [S]).

%% print_violations(+Schedule)
print_violations(Schedule) :-
    nl,
    write('========================================'), nl,
    write('        VIOLATION REPORT                '), nl,
    write('========================================'), nl,
    detect_violations(Schedule, Vs),
    ( Vs = [] ->
        write('  No violations detected. Schedule is valid.'), nl
    ;
        forall(member(V, Vs), (write('  VIOLATION: '), write(V), nl))
    ).

/* ============================================================
   SECTION 7: TOP-LEVEL ENTRY POINTS
   ============================================================ */

%% main/0 - find and display one feasible schedule
main :-
    nl,
    write('=== Campus Resource Scheduling System ==='), nl,
    write('=== Spring 2026 | Zadem & Allouch GL3/1 ==='), nl,
    nl,
    write('Searching for a feasible schedule...'), nl,
    ( generate_schedule(Schedule) ->
        write('Feasible schedule found!'), nl,
        print_schedule(Schedule),
        print_energy_report(Schedule),
        print_violations(Schedule),
        print_scores(Schedule)
    ;
        write('ERROR: No feasible schedule found.'), nl,
        write('Hint: Consider relaxing energy thresholds or adding rooms.'), nl
    ).

%% best_schedule_main/0 - find and display the OPTIMAL schedule
best_schedule_main :-
    nl,
    write('=== Searching for OPTIMAL schedule... ==='), nl,
    ( find_best_schedule(Best, BestScore) ->
        format('Optimal schedule found (score = ~4f)~n', [BestScore]),
        print_schedule(Best),
        print_energy_report(Best),
        print_violations(Best),
        print_scores(Best)
    ;
        write('No feasible schedule found.'), nl
    ).

%% test_no_energy/0 - M1 test: schedule without energy enforcement
test_no_energy :-
    nl,
    write('=== Milestone 1 Test (no energy constraint) ==='), nl,
    ( generate_schedule_noE(Schedule) ->
        write('Schedule generated (no energy enforcement):'), nl,
        print_schedule(Schedule),
        print_violations(Schedule)
    ;
        write('No schedule found even without energy constraints.'), nl
    ).

/* ============================================================
   SECTION 8: UTILITY PREDICATES
   ============================================================ */

%% my_sum(+List, -Sum)
my_sum([], 0).
my_sum([H | T], Sum) :-
    my_sum(T, Rest),
    Sum is H + Rest.

%% my_max(+List, -Max)  - list must be non-empty
my_max([X], X) :- !.
my_max([X | Xs], Max) :-
    my_max(Xs, M1),
    ( X >= M1 -> Max = X ; Max = M1 ).

%% my_min(+List, -Min)  - list must be non-empty
my_min([X], X) :- !.
my_min([X | Xs], Min) :-
    my_min(Xs, M1),
    ( X =< M1 -> Min = X ; Min = M1 ).

%% my_numlist(+Low, +High, -List)
my_numlist(L, H, []) :- L > H, !.
my_numlist(L, H, [L | T]) :-
    L =< H,
    L1 is L + 1,
    my_numlist(L1, H, T).
