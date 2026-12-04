SRC := $(wildcard *.lp)
OBJ := $(SRC:%.lp=%.lpo)

default: $(OBJ)

$(OBJ)&: $(SRC)
	lambdapi check -c $^

clean:
	rm -f $(OBJ)

install: $(OBJ)
	@set -e; \
	 staging=$$(mktemp -d); \
	 trap 'rm -rf "$$staging"' EXIT; \
	 cp -p lambdapi.pkg $(SRC) $(OBJ) "$$staging/"; \
	 cd "$$staging"; \
	 lambdapi install

uninstall:
	lambdapi uninstall
