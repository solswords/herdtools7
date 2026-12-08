type Signal of exception {payload: integer};
type Other of exception {payload: integer};

func fail() => integer
begin
    throw Other {payload = 7};
end;

func main() => integer
begin
    try
        throw Signal {payload = fail()};
    catch
        when Signal => return 91;
        when e: Other => return e.payload;
    end;
end;
