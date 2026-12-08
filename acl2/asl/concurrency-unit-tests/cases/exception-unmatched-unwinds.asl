type Signal of exception {payload: integer};
type Other of exception {payload: integer};

func relay(caller: integer)
begin
    try
        let local = caller + 1;
        throw Signal {payload = local};
    catch
        when Other => assert FALSE;
    end;
end;

func main() => integer
begin
    let caller = 17;
    try
        relay(caller);
        return 99;
    catch
        when e: Signal => return caller + e.payload;
    end;
end;
