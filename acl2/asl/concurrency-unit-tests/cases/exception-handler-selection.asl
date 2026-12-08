type Signal of exception {payload: integer};
type Other of exception {payload: integer};

func main() => integer
begin
    try
        throw Signal {payload = 7};
    catch
        when Other => return 91;
        when e: Signal => return e.payload;
        otherwise => return 92;
    end;
end;
