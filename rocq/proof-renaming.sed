# Extra substitutions for names in generated Leo proof packages.
# Applied to the target name after the stdlib substitutions.
/^'/s/'//g
s@/@_@g
s/^if$/if_/
